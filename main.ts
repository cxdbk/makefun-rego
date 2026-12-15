// Basic Rego evaluator subset (local skeleton for make.fun spec-rego evaluation).
// NOTE: the real campaign submission is plain JS in src/index.js inside the
// campaign repository, one leaf at a time; this file only proves the core
// semantics locally. API mirrors the spec: rego({modules,data,input,query,strict})
// returns canonical JSON text shaped like `opa eval --format json`.
export class RegoError extends Error {
  code: string;
  constructor(code: string, message: string) { super(message); this.code = code; }
}
const UNDEF = Symbol("undef");
type Env = Map<string, any>;
type Node = any;

export class RegoSet {
  items: any[];
  constructor(items: any[] = []) {
    this.items = [];
    for (const i of items) if (!this.items.some((x) => eq(x, i))) this.items.push(i);
  }
}
export function eq(a: any, b: any): boolean {
  if (a instanceof RegoSet && b instanceof RegoSet)
    return a.items.length === b.items.length && a.items.every((x) => b.items.some((y) => eq(x, y)));
  if (Array.isArray(a) && Array.isArray(b)) return a.length === b.length && a.every((x, i) => eq(x, b[i]));
  if (a && b && typeof a === "object" && typeof b === "object") {
    const ka = Object.keys(a), kb = Object.keys(b);
    return ka.length === kb.length && ka.every((k) => k in b && eq(a[k], b[k]));
  }
  return a === b;
}
export function canonical(v: any): any {
  if (v instanceof RegoSet)
    return v.items.map(canonical).sort((x, y) => (JSON.stringify(x) < JSON.stringify(y) ? -1 : 1));
  if (Array.isArray(v)) return v.map(canonical);
  if (v && typeof v === "object") {
    const o: any = {};
    for (const k of Object.keys(v).sort()) o[k] = canonical(v[k]);
    return o;
  }
  return Object.is(v, -0) ? 0 : v;
}
const canonText = (v: any) => JSON.stringify(canonical(v));

// ---------- lexer ----------
interface Tok { t: string; v: any; row: number; col: number }
function lex(src: string): Tok[] {
  const toks: Tok[] = []; let i = 0, row = 1, col = 1;
  const push = (t: string, v: any, r = row, c = col) => toks.push({ t, v, row: r, col: c });
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\n") { push("sep", ";"); i++; row++; col = 1; continue; }
    if (" \t\r".includes(ch)) { i++; col++; continue; }
    if (ch === "#") { while (i < src.length && src[i] !== "\n") i++; continue; }
    const r0 = row, c0 = col;
    if (/[0-9]/.test(ch)) {
      const m = src.slice(i).match(/^\d+(\.\d+)?([eE][+-]?\d+)?/)![0];
      push("num", Number(m), r0, c0); i += m.length; col += m.length; continue;
    }
    if (ch === '"' || ch === "`") {
      if (ch === "`") { const e = src.indexOf("`", i + 1); if (e < 0) throw perr("unterminated raw string");
        push("str", src.slice(i + 1, e), r0, c0); col += e - i + 1; i = e + 1; continue; }
      let j = i + 1; while (j < src.length && src[j] !== '"') { if (src[j] === "\\") j++; j++; }
      if (j >= src.length) throw perr("unterminated string");
      push("str", JSON.parse(src.slice(i, j + 1)), r0, c0); col += j - i + 1; i = j + 1; continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      const m = src.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/)![0];
      push("id", m, r0, c0); i += m.length; col += m.length; continue;
    }
    const three = src.slice(i, i + 3), two = src.slice(i, i + 2);
    if (["!==", "==", "!=", "<=", ">=", ":="].includes(three) || ["==", "!=", "<=", ">=", ":="].includes(two)) {
      const op = three.length === 3 && ["!=="].includes(three) ? three : two;
      push("op", op, r0, c0); i += op.length; col += op.length; continue;
    }
    if ("{}[](),.;:|=<>+-*/%".includes(ch)) { push("op", ch, r0, c0); i++; col++; continue; }
    throw perr(`unexpected character ${JSON.stringify(ch)}`);
  }
  push("eof", "");
  return toks;
}
const perr = (m: string) => new RegoError("rego_parse_error", m);

// ---------- parser ----------
class Parser {
  toks: Tok[]; p = 0;
  constructor(src: string) { this.toks = lex(src); }
  peek(k = 0): Tok { return this.toks[Math.min(this.p + k, this.toks.length - 1)]; }
  next(): Tok { return this.toks[this.p++]; }
  atOp(v: string) { const t = this.peek(); return t.t === "op" && t.v === v; }
  atId(v: string) { const t = this.peek(); return t.t === "id" && t.v === v; }
  eatOp(v: string) { if (this.atOp(v)) { this.p++; return true; } return false; }
  eatId(v: string) { if (this.atId(v)) { this.p++; return true; } return false; }
  expectOp(v: string) { if (!this.eatOp(v)) throw perr(`expected ${v}, got ${this.peek().v}`); }
  skipSep() { while (this.peek().t === "sep" || this.atOp(";")) this.p++; }

  parseQuery(): Node[] { const b = this.parseBodyUntil(["eof"]); return b; }
  parseBodyUntil(endOps: string[]): Node[] {
    const exprs: Node[] = [];
    this.skipSep();
    while (!(this.peek().t === "eof" || endOps.some((o) => this.atOp(o)))) {
      exprs.push(this.parseExpr());
      if (this.peek().t === "sep" || this.atOp(";")) this.skipSep();
      else if (!(this.peek().t === "eof" || endOps.some((o) => this.atOp(o))))
        throw perr(`expected separator, got ${this.peek().v}`);
    }
    return exprs;
  }
  parseExpr(): Node {
    if (this.eatId("not")) return { t: "not", expr: this.parseExpr() };
    if (this.eatId("some")) {
      const vars = [this.expectId()];
      while (this.eatOp(",")) vars.push(this.expectId());
      if (this.eatId("in")) return { t: "someIn", vars, coll: this.parseTerm() };
      return { t: "someDecl", vars };
    }
    if (this.eatId("every")) {
      const vars = [this.expectId()];
      while (this.eatOp(",")) vars.push(this.expectId());
      if (!this.eatId("in")) throw perr("every needs `in`");
      const coll = this.parseTerm();
      this.expectOp("{"); const body = this.parseBodyUntil(["}"]); this.expectOp("}");
      return { t: "every", vars, coll, body };
    }
    // k, v in coll
    if (this.peek().t === "id" && this.peek(1).v === "," && this.peek(2).t === "id" && this.peek(3).v === "in") {
      const k = this.next().v; this.next(); const v = this.next().v; this.next();
      return { t: "in2", k: { t: "var", name: k }, v: { t: "var", name: v }, coll: this.parseTerm() };
    }
    const left = this.parseTerm();
    const t = this.peek();
    if (t.t === "op" && [":=", "=", "==", "!=", "<", "<=", ">", ">="].includes(t.v)) {
      this.next(); return { t: "bin", op: t.v, l: left, r: this.parseTerm() };
    }
    if (this.eatId("in")) return { t: "in2", k: null, v: left, coll: this.parseTerm() };
    return left;
  }
  expectId(): string { const t = this.next(); if (t.t !== "id") throw perr(`expected identifier, got ${t.v}`); return t.v; }
  parseTerm(): Node { return this.parseAdd(); }
  parseAdd(): Node {
    let l = this.parseMul();
    while (this.atOp("+") || this.atOp("-")) { const op = this.next().v; l = { t: "bin", op, l, r: this.parseMul() }; }
    return l;
  }
  parseMul(): Node {
    let l = this.parseUnary();
    while (this.atOp("*") || this.atOp("/") || this.atOp("%")) { const op = this.next().v; l = { t: "bin", op, l, r: this.parseUnary() }; }
    return l;
  }
  parseUnary(): Node {
    if (this.eatOp("-")) return { t: "un", op: "-", x: this.parseUnary() };
    return this.parsePostfix(this.parsePrimary());
  }
  parsePostfix(node: Node): Node {
    for (;;) {
      if (this.eatOp(".")) {
        const name = this.expectId();
        node = node.t === "ref" ? { ...node, path: [...node.path, { t: "lit", v: name }] }
          : { t: "ref", base: node, path: [{ t: "lit", v: name }] };
      } else if (this.atOp("(") && (node.t === "var" || (node.t === "ref" && node.base.t === "var" && node.path.every((p: Node) => p.t === "lit")))) {
        const name = node.t === "var" ? node.name : [node.base.name, ...node.path.map((p: Node) => p.v)].join(".");
        this.next(); this.skipSep(); const args: Node[] = [];
        if (!this.atOp(")")) { args.push(this.parseTerm()); while (this.eatOp(",")) { this.skipSep(); args.push(this.parseTerm()); } }
        this.skipSep(); this.expectOp(")");
        node = { t: "call", name, args };
      } else if (this.eatOp("[")) {
        this.skipSep(); const idx = this.parseTerm(); this.skipSep(); this.expectOp("]");
        node = node.t === "ref" ? { ...node, path: [...node.path, idx] } : { t: "ref", base: node, path: [idx] };
      } else return node;
    }
  }
  parsePrimary(): Node {
    const t = this.next();
    if (t.t === "num" || t.t === "str") return { t: "lit", v: t.v };
    if (t.t === "id") {
      if (t.v === "true") return { t: "lit", v: true };
      if (t.v === "false") return { t: "lit", v: false };
      if (t.v === "null") return { t: "lit", v: null };
      // dotted name possibly a builtin call: object.get(...)
      let name = t.v; const parts = [t.v];
      while (this.atOp(".") && this.peek(1).t === "id" && this.peek(2).v === "(") {
        this.next(); const seg = this.next().v; parts.push(seg); name += "." + seg;
      }
      if (this.atOp("(")) {
        this.next(); this.skipSep(); const args: Node[] = [];
        if (!this.atOp(")")) { args.push(this.parseTerm()); while (this.eatOp(",")) { this.skipSep(); args.push(this.parseTerm()); } }
        this.skipSep(); this.expectOp(")");
        return { t: "call", name, args };
      }
      if (parts.length > 1) { // shouldn't happen (loop requires '('), kept for safety
        let node: Node = { t: "var", name: parts[0] };
        for (const s of parts.slice(1)) node = { t: "ref", base: node, path: [{ t: "lit", v: s }] };
        return node;
      }
      return { t: "var", name: t.v, row: t.row, col: t.col };
    }
    if (t.t === "op" && t.v === "(") { this.skipSep(); const e = this.parseExpr(); this.skipSep(); this.expectOp(")"); return e; }
    if (t.t === "op" && t.v === "[") {
      this.skipSep();
      if (this.eatOp("]")) return { t: "arr", items: [] };
      const first = this.parseTerm(); this.skipSep();
      if (this.eatOp("|")) { const body = this.parseBodyUntil(["]"]); this.expectOp("]"); return { t: "comp", kind: "arr", head: first, body }; }
      const items = [first];
      while (this.eatOp(",")) { this.skipSep(); if (this.atOp("]")) break; items.push(this.parseTerm()); this.skipSep(); }
      this.expectOp("]"); return { t: "arr", items };
    }
    if (t.t === "op" && t.v === "{") {
      this.skipSep();
      if (this.eatOp("}")) return { t: "obj", pairs: [] };
      const first = this.parseTerm(); this.skipSep();
      if (this.eatOp("|")) { const body = this.parseBodyUntil(["}"]); this.expectOp("}"); return { t: "comp", kind: "set", head: first, body }; }
      if (this.eatOp(":")) {
        const val = this.parseTerm(); this.skipSep();
        if (this.eatOp("|")) { const body = this.parseBodyUntil(["}"]); this.expectOp("}"); return { t: "comp", kind: "obj", head: first, val, body }; }
        const pairs = [[first, val]];
        while (this.eatOp(",")) { this.skipSep(); if (this.atOp("}")) break;
          const k = this.parseTerm(); this.expectOp(":"); pairs.push([k, this.parseTerm()]); this.skipSep(); }
        this.expectOp("}"); return { t: "obj", pairs };
      }
      const items = [first];
      while (this.eatOp(",")) { this.skipSep(); if (this.atOp("}")) break; items.push(this.parseTerm()); this.skipSep(); }
      this.expectOp("}"); return { t: "set", items };
    }
    throw perr(`unexpected token ${JSON.stringify(t.v)} at ${t.row}:${t.col}`);
  }
  parseModule(): { pkg: string; rules: Node[] } {
    this.skipSep(); let pkg = "";
    if (this.eatId("package")) {
      const parts = [this.expectId()];
      while (this.eatOp(".")) parts.push(this.expectId());
      pkg = parts.join(".");
    }
    const rules: Node[] = [];
    for (;;) {
      this.skipSep();
      if (this.peek().t === "eof") break;
      if (this.eatId("import")) { while (this.peek().t !== "sep" && this.peek().t !== "eof") this.next(); continue; }
      rules.push(this.parseRule(pkg));
    }
    return { pkg, rules };
  }
  parseRule(pkg: string): Node {
    const isDefault = this.eatId("default");
    const name = this.expectId();
    let params: string[] | null = null, contains: Node = null, key: Node = null, value: Node = null;
    if (this.atOp("(")) {
      this.next(); params = [];
      if (!this.atOp(")")) { params.push(this.expectId()); while (this.eatOp(",")) params.push(this.expectId()); }
      this.expectOp(")");
    }
    if (this.eatId("contains")) contains = this.parseTerm();
    else if (this.eatOp("[")) { key = this.parseTerm(); this.expectOp("]"); }
    if (this.atOp(":=") || this.atOp("=")) { this.next(); value = this.parseTerm(); }
    let body: Node[] = [];
    if (this.eatId("if")) {
      if (this.eatOp("{")) { body = this.parseBodyUntil(["}"]); this.expectOp("}"); }
      else body = [this.parseExpr()];
    } else if (this.eatOp("{")) { body = this.parseBodyUntil(["}"]); this.expectOp("}"); }
    if (this.atId("else")) throw perr("else rules not supported in this subset");
    return { pkg, name, params, contains, key, value, body, isDefault };
  }
}

// ---------- evaluation ----------
interface Ctx {
  data: any; input: any; rules: Map<string, Node[]>; // "pkg.name" -> defs
  memo: Map<string, any>; busy: Set<string>; pkg: string; locals: Set<string>;
}
function collectLocals(exprs: Node[], into = new Set<string>()): Set<string> {
  for (const e of exprs) {
    if (e.t === "bin" && e.op === ":=" && e.l.t === "var") into.add(e.l.name);
    if (e.t === "someDecl" || e.t === "someIn" || e.t === "every") e.vars.forEach((v: string) => into.add(v));
  }
  return into;
}
function* evalBody(exprs: Node[], i: number, env: Env, ctx: Ctx): Generator<Env> {
  if (i >= exprs.length) { yield env; return; }
  for (const e2 of evalExpr(exprs[i], env, ctx)) yield* evalBody(exprs, i + 1, e2, ctx);
}
function* evalExpr(e: Node, env: Env, ctx: Ctx): Generator<Env> {
  if (e.t === "someDecl") { const n = new Map(env); e.vars.forEach((v: string) => n.delete(v)); yield n; return; }
  if (e.t === "someIn" || e.t === "every") {
    for (const [coll, env1] of evalTerm(e.coll, env, ctx)) {
      const entries = entriesOf(coll);
      if (e.t === "someIn") {
        for (const [k, v] of entries) {
          let n: Env | null = env1;
          if (e.vars.length === 2) n = bind(n, e.vars[0], k);
          if (n) n = bind(n, e.vars[e.vars.length - 1], v);
          if (n) yield n;
        }
      } else {
        let ok = true;
        for (const [k, v] of entries) {
          let n: Env | null = new Map(env1);
          if (e.vars.length === 2) n = bind(n, e.vars[0], k);
          if (n) n = bind(n, e.vars[e.vars.length - 1], v);
          const sub = { ...ctx, locals: new Set([...ctx.locals, ...e.vars, ...collectLocals(e.body)]) };
          if (!n || ![...evalBody(e.body, 0, n, sub)].length) { ok = false; break; }
        }
        if (ok) yield env1;
      }
    }
    return;
  }
  if (e.t === "not") {
    // Negation as failure; vars bound inside do not escape (subset: ground-ish use).
    if (![...evalExpr(e.expr, new Map(env), ctx)].length) yield env;
    return;
  }
  if (e.t === "in2") {
    for (const [coll, env1] of evalTerm(e.coll, env, ctx))
      for (const [k, v] of entriesOf(coll)) yield* inBind(e, k, v, env1, ctx);
    return;
  }
  if (e.t === "bin") {
    if (e.op === ":=") {
      if (e.l.t !== "var") throw perr(":= needs a variable");
      for (const [v, env1] of evalTerm(e.r, env, ctx)) {
        const n = new Map(env1); n.set(e.l.name, v); yield n;
      }
      return;
    }
    if (e.op === "=") { yield* unify(e.l, e.r, env, ctx); return; }
    if (["==", "!=", "<", "<=", ">", ">="].includes(e.op)) {
      for (const [a, e1] of evalTerm(e.l, env, ctx))
        for (const [b, e2] of evalTerm(e.r, e1, ctx))
          if (compare(e.op, a, b)) yield e2;
      return;
    }
  }
  for (const [v, env1] of evalTerm(e, env, ctx)) if (v !== false) yield env1;
}
function* inBind(e: Node, k: any, v: any, env: Env, ctx: Ctx): Generator<Env> {
  let envs: Env[] = [env];
  if (e.k) { envs = []; for (const x of unify(e.k, { t: "lit", v: k }, env, ctx)) envs.push(x); }
  for (const x of envs) yield* unify(e.v, { t: "lit", v }, x, ctx);
}
function entriesOf(coll: any): [any, any][] {
  if (Array.isArray(coll)) return coll.map((v, i) => [i, v]);
  if (coll instanceof RegoSet) return coll.items.map((v) => [v, v]);
  if (coll && typeof coll === "object") return Object.entries(coll);
  return [];
}
function bind(env: Env, name: string, v: any): Env | null {
  if (name === "_") return env;
  if (env.has(name)) return eq(env.get(name), v) ? env : null;
  const n = new Map(env); n.set(name, v); return n;
}
function compare(op: string, a: any, b: any): boolean {
  switch (op) {
    case "==": return eq(a, b); case "!=": return !eq(a, b);
    case "<": return cmp(a, b) < 0; case "<=": return cmp(a, b) <= 0;
    case ">": return cmp(a, b) > 0; case ">=": return cmp(a, b) >= 0;
  }
  return false;
}
// Rego total order (subset): null < false < true < number < string < array < object < set
function rank(v: any): number {
  if (v === null) return 0; if (typeof v === "boolean") return v ? 2 : 1;
  if (typeof v === "number") return 3; if (typeof v === "string") return 4;
  if (Array.isArray(v)) return 5; if (v instanceof RegoSet) return 7; return 6;
}
function cmp(a: any, b: any): number {
  if (eq(a, b)) return 0;
  if (rank(a) !== rank(b)) return rank(a) - rank(b);
  if (typeof a === "number" || typeof a === "string") return a < b ? -1 : 1;
  return canonText(a) < canonText(b) ? -1 : 1;
}
function* unify(a: Node, b: Node, env: Env, ctx: Ctx): Generator<Env> {
  const aVar = a.t === "var" && !env.has(a.name) && !isRuleRef(a.name, ctx);
  const bVar = b.t === "var" && !env.has(b.name) && !isRuleRef(b.name, ctx);
  if (aVar && bVar) return; // both unbound: undefined in this subset
  if (aVar) { for (const [v, e1] of evalTerm(b, env, ctx)) { const n = bind(e1, a.name, v); if (n) yield n; } return; }
  if (bVar) { for (const [v, e1] of evalTerm(a, env, ctx)) { const n = bind(e1, b.name, v); if (n) yield n; } return; }
  if (a.t === "arr" || a.t === "obj") {
    for (const [v, e1] of evalTerm(b, env, ctx)) yield* matchPattern(a, v, e1, ctx);
    return;
  }
  if (b.t === "arr" || b.t === "obj") {
    for (const [v, e1] of evalTerm(a, env, ctx)) yield* matchPattern(b, v, e1, ctx);
    return;
  }
  for (const [va, e1] of evalTerm(a, env, ctx))
    for (const [vb, e2] of evalTerm(b, e1, ctx)) if (eq(va, vb)) yield e2;
}
function* matchPattern(p: Node, v: any, env: Env, ctx: Ctx): Generator<Env> {
  if (p.t === "var") { const n = bind(env, p.name, v); if (n) yield n; return; }
  if (p.t === "arr") {
    if (!Array.isArray(v) || v.length !== p.items.length) return;
    let envs = [env];
    for (let i = 0; i < p.items.length; i++) {
      const next: Env[] = [];
      for (const e of envs) for (const x of matchPattern(p.items[i], v[i], e, ctx)) next.push(x);
      envs = next;
    }
    yield* envs; return;
  }
  if (p.t === "obj") {
    if (!v || typeof v !== "object" || Array.isArray(v) || v instanceof RegoSet) return;
    if (Object.keys(v).length !== p.pairs.length) return;
    let envs = [env];
    for (const [kn, vn] of p.pairs) {
      const next: Env[] = [];
      for (const e of envs) for (const [k, e1] of evalTerm(kn, e, ctx)) {
        if (!(String(k) in v)) continue;
        for (const x of matchPattern(vn, v[String(k)], e1, ctx)) next.push(x);
      }
      envs = next;
    }
    yield* envs; return;
  }
  for (const [pv, e1] of evalTerm(p, env, ctx)) if (eq(pv, v)) yield e1;
}
function isRuleRef(name: string, ctx: Ctx): boolean {
  return !!ctx.pkg && !ctx.locals.has(name) && ctx.rules.has(`${ctx.pkg}.${name}`);
}
function* evalTerm(n: Node, env: Env, ctx: Ctx): Generator<[any, Env]> {
  switch (n.t) {
    case "lit": yield [n.v, env]; return;
    case "var": {
      if (n.name === "_") return;
      if (env.has(n.name)) { yield [env.get(n.name), env]; return; }
      if (n.name === "input") { if (ctx.input !== undefined) yield [ctx.input, env]; return; }
      if (n.name === "data") { yield [dataRoot(ctx), env]; return; }
      if (isRuleRef(n.name, ctx)) {
        const v = evalRule(`${ctx.pkg}.${n.name}`, ctx);
        if (v !== UNDEF) yield [v, env];
      }
      return;
    }
    case "arr": case "set": {
      let acc: [any[], Env][] = [[[], env]];
      for (const item of n.items) {
        const next: [any[], Env][] = [];
        for (const [vals, e] of acc) for (const [v, e2] of evalTerm(item, e, ctx)) next.push([[...vals, v], e2]);
        acc = next;
      }
      for (const [vals, e] of acc) yield [n.t === "set" ? new RegoSet(vals) : vals, e];
      return;
    }
    case "obj": {
      let acc: [any, Env][] = [[{}, env]];
      for (const [kn, vn] of n.pairs) {
        const next: [any, Env][] = [];
        for (const [o, e] of acc)
          for (const [k, e1] of evalTerm(kn, e, ctx))
            for (const [v, e2] of evalTerm(vn, e1, ctx)) next.push([{ ...o, [String(k)]: v }, e2]);
        acc = next;
      }
      yield* acc; return;
    }
    case "comp": {
      const locals = new Set([...ctx.locals, ...collectLocals(n.body)]);
      const sub = { ...ctx, locals };
      const vals: any[] = []; const obj: any = {};
      for (const e1 of evalBody(n.body, 0, new Map(env), sub)) {
        for (const [h, e2] of evalTerm(n.head, e1, sub)) {
          if (n.kind === "obj") {
            for (const [v] of evalTerm(n.val, e2, sub)) {
              if (String(h) in obj && !eq(obj[String(h)], v))
                throw new RegoError("eval_conflict_error", "object keys must be unique");
              obj[String(h)] = v;
            }
          } else vals.push(h);
        }
      }
      yield [n.kind === "arr" ? vals : n.kind === "set" ? new RegoSet(vals) : obj, env];
      return;
    }
    case "un": {
      for (const [v, e] of evalTerm(n.x, env, ctx)) {
        if (typeof v !== "number") throw new RegoError("rego_type_error", "unary minus needs number");
        yield [-v, e];
      }
      return;
    }
    case "bin": { // arithmetic
      for (const [a, e1] of evalTerm(n.l, env, ctx))
        for (const [b, e2] of evalTerm(n.r, e1, ctx)) yield [arith(n.op, a, b), e2];
      return;
    }
    case "ref": yield* evalRef(n, env, ctx); return;
    case "call": {
      let acc: [any[], Env][] = [[[], env]];
      for (const arg of n.args) {
        const next: [any[], Env][] = [];
        for (const [vals, e] of acc) for (const [v, e2] of evalTerm(arg, e, ctx)) next.push([[...vals, v], e2]);
        acc = next;
      }
      for (const [vals, e] of acc) {
        const v = callFunction(n.name, vals, ctx);
        if (v !== UNDEF) yield [v, e];
      }
      return;
    }
  }
  // expression used as term, e.g. parenthesised comparison
  for (const e1 of evalExpr(n, env, ctx)) yield [true, e1];
}
function arith(op: string, a: any, b: any): any {
  if (op === "+" && a instanceof RegoSet && b instanceof RegoSet) return new RegoSet([...a.items, ...b.items]);
  if (typeof a !== "number" || typeof b !== "number")
    throw new RegoError("rego_type_error", `operator ${op} needs numbers`);
  switch (op) {
    case "+": return a + b; case "-": return a - b; case "*": return a * b;
    case "/": if (b === 0) throw new RegoError("eval_builtin_error", "div: divide by zero"); return a / b;
    case "%": if (b === 0) throw new RegoError("eval_builtin_error", "rem: divide by zero"); return a % b;
  }
  throw perr(`bad operator ${op}`);
}
function dataRoot(ctx: Ctx): any {
  const root: any = JSON.parse(JSON.stringify(ctx.data ?? {}));
  for (const key of ctx.rules.keys()) {
    const parts = key.split("."); let cur = root;
    for (const p of parts.slice(0, -1)) cur = cur[p] ??= {};
    const v = evalRule(key, ctx);
    if (v !== UNDEF) cur[parts[parts.length - 1]] = v;
  }
  return root;
}
function* evalRef(n: Node, env: Env, ctx: Ctx): Generator<[any, Env]> {
  // data.pkg.rule... resolution (longest rule match, then traverse)
  if (n.base.t === "var" && n.base.name === "data" && n.path.every((p: Node) => p.t === "lit")) {
    const parts = n.path.map((p: Node) => String(p.v));
    for (let len = parts.length; len >= 1; len--) {
      const key = parts.slice(0, len).join(".");
      if (ctx.rules.has(key)) {
        let v = evalRule(key, ctx);
        if (v === UNDEF) return;
        for (const p of parts.slice(len)) {
          v = getMember(v, p);
          if (v === UNDEF) return;
        }
        yield [v, env]; return;
      }
    }
    let v: any = ctx.data ?? {};
    for (const p of parts) { v = getMember(v, p); if (v === UNDEF) return; }
    yield [v, env]; return;
  }
  let acc: [any, Env][] = [...evalTerm(n.base, env, ctx)];
  for (const idxNode of n.path) {
    const next: [any, Env][] = [];
    for (const [cur, e] of acc) {
      if (idxNode.t === "var" && !e.has(idxNode.name)) {
        for (const [k, v] of entriesOf(cur)) {
          const nEnv = bind(e, idxNode.name, k);
          if (nEnv) next.push([v, nEnv]);
        }
      } else {
        for (const [k, e1] of evalTerm(idxNode, e, ctx)) {
          const v = getMember(cur, k);
          if (v !== UNDEF) next.push([v, e1]);
        }
      }
    }
    acc = next;
  }
  yield* acc;
}
function getMember(cur: any, k: any): any {
  if (Array.isArray(cur)) return typeof k === "number" && k >= 0 && k < cur.length ? cur[k] : UNDEF;
  if (cur instanceof RegoSet) return cur.items.some((x) => eq(x, k)) ? k : UNDEF;
  if (cur && typeof cur === "object") return String(k) in cur ? cur[String(k)] : UNDEF;
  return UNDEF;
}
function evalRule(key: string, ctx: Ctx): any {
  if (ctx.memo.has(key)) return ctx.memo.get(key);
  if (ctx.busy.has(key)) throw new RegoError("rego_type_error", `rule ${key} is recursive`);
  const defs = ctx.rules.get(key) ?? [];
  ctx.busy.add(key);
  try {
    const pkg = key.slice(0, key.lastIndexOf("."));
    const normal = defs.filter((d) => !d.isDefault && !d.params);
    const dflt = defs.find((d) => d.isDefault);
    let result: any = UNDEF;
    if (normal.some((d) => d.contains !== null || d.key !== null)) {
      if (normal.some((d) => d.contains !== null)) {
        const items: any[] = [];
        for (const d of normal) {
          const sub = { ...ctx, pkg, locals: collectLocals(d.body) };
          for (const e of evalBody(d.body, 0, new Map(), sub))
            for (const [v] of evalTerm(d.contains, e, sub)) items.push(v);
        }
        result = new RegoSet(items);
      } else {
        const obj: any = {};
        for (const d of normal) {
          const sub = { ...ctx, pkg, locals: collectLocals(d.body) };
          for (const e of evalBody(d.body, 0, new Map(), sub))
            for (const [k, e2] of evalTerm(d.key, e, sub))
              for (const [v] of evalTerm(d.value ?? { t: "lit", v: true }, e2, sub)) {
                if (String(k) in obj && !eq(obj[String(k)], v))
                  throw new RegoError("eval_conflict_error", "complete rules must not produce multiple outputs");
                obj[String(k)] = v;
              }
        }
        result = obj;
      }
    } else {
      const values: any[] = [];
      for (const d of normal) {
        const sub = { ...ctx, pkg, locals: collectLocals(d.body) };
        for (const e of evalBody(d.body, 0, new Map(), sub)) {
          const head = d.value ?? { t: "lit", v: true };
          for (const [v] of evalTerm(head, e, sub)) values.push(v);
        }
      }
      if (values.length) {
        if (!values.every((v) => eq(v, values[0])))
          throw new RegoError("eval_conflict_error", "complete rules must not produce multiple outputs");
        result = values[0];
      } else if (dflt) {
        const sub = { ...ctx, pkg, locals: new Set<string>() };
        for (const [v] of evalTerm(dflt.value, new Map(), sub)) result = v;
      }
    }
    ctx.memo.set(key, result);
    return result;
  } finally { ctx.busy.delete(key); }
}
function callFunction(name: string, args: any[], ctx: Ctx): any {
  const bare = name.startsWith("data.") ? name.slice(5) : name;
  const key = ctx.pkg && ctx.rules.has(`${ctx.pkg}.${bare}`) ? `${ctx.pkg}.${bare}` : bare;
  const defs = (ctx.rules.get(key) ?? []).filter((d) => d.params);
  if (defs.length) {
    const values: any[] = [];
    for (const d of defs) {
      if (d.params.length !== args.length) continue;
      const env: Env = new Map(d.params.map((p: string, i: number) => [p, args[i]]));
      const sub = { ...ctx, pkg: d.pkg, locals: new Set([...d.params, ...collectLocals(d.body)]) };
      for (const e of evalBody(d.body, 0, env, sub))
        for (const [v] of evalTerm(d.value ?? { t: "lit", v: true }, e, sub)) values.push(v);
    }
    if (!values.length) return UNDEF;
    if (!values.every((v) => eq(v, values[0])))
      throw new RegoError("eval_conflict_error", "functions must not produce multiple outputs");
    return values[0];
  }
  const fn = BUILTINS[name];
  if (!fn) throw new RegoError("rego_type_error", `undefined function ${name}`);
  return fn(...args);
}
const num = (v: any) => { if (typeof v !== "number") throw new RegoError("rego_type_error", "expected number"); return v; };
const str = (v: any) => { if (typeof v !== "string") throw new RegoError("rego_type_error", "expected string"); return v; };
const arr = (v: any) => { if (!Array.isArray(v)) throw new RegoError("rego_type_error", "expected array"); return v; };
const collItems = (v: any) => v instanceof RegoSet ? v.items : arr(v);
const BUILTINS: Record<string, (...a: any[]) => any> = {
  count: (x) => x instanceof RegoSet ? x.items.length : Array.isArray(x) || typeof x === "string" ? x.length : Object.keys(x).length,
  sum: (x) => collItems(x).reduce((s, v) => s + num(v), 0),
  max: (x) => { const i = collItems(x); return i.length ? i.reduce((m, v) => cmp(v, m) > 0 ? v : m) : UNDEF; },
  min: (x) => { const i = collItems(x); return i.length ? i.reduce((m, v) => cmp(v, m) < 0 ? v : m) : UNDEF; },
  sort: (x) => [...collItems(x)].sort(cmp),
  concat: (sep, xs) => arr(xs).map(str).join(str(sep)),
  lower: (s) => str(s).toLowerCase(), upper: (s) => str(s).toUpperCase(),
  contains: (s, sub) => str(s).includes(str(sub)),
  startswith: (s, p) => str(s).startsWith(str(p)), endswith: (s, p) => str(s).endsWith(str(p)),
  split: (s, d) => str(s).split(str(d)), trim: (s, cut) => str(s).replace(new RegExp(`^[${cut}]+|[${cut}]+$`, "g"), ""),
  abs: (x) => Math.abs(num(x)), ceil: (x) => Math.ceil(num(x)), floor: (x) => Math.floor(num(x)), round: (x) => Math.round(num(x)),
  type_name: (x) => x === null ? "null" : x instanceof RegoSet ? "set" : Array.isArray(x) ? "array" : typeof x === "object" ? "object" : typeof x,
  keys: (o) => new RegoSet(Object.keys(o)),
  "object.get": (o, k, dflt) => String(k) in o ? o[String(k)] : dflt,
  "object.keys": (o) => new RegoSet(Object.keys(o)),
  "array.concat": (a, b) => [...arr(a), ...arr(b)],
  "array.reverse": (a) => [...arr(a)].reverse(),
  "numbers.range": (a, b) => { const r = []; for (let i = a; i <= b; i++) r.push(i); return r; },
  set_diff: (a, b) => new RegoSet(collItems(a).filter((x) => !collItems(b).some((y) => eq(x, y)))),
  intersection: (s) => collItems(s).reduce((acc: any, x: any) => acc === null ? new RegoSet(collItems(x))
    : new RegoSet(acc.items.filter((y: any) => collItems(x).some((z) => eq(y, z)))), null) ?? new RegoSet(),
  union: (s) => new RegoSet(collItems(s).flatMap((x) => collItems(x))),
  "json.marshal": (x) => canonText(x), "json.unmarshal": (s) => JSON.parse(str(s)),
  "regex.match": (pat, s) => new RegExp(str(pat)).test(str(s)),
  sprintf: (fmt, args) => { let i = 0; return str(fmt).replace(/%[vds%]/g, (m) => m === "%%" ? "%" : String(canonical(arr(args)[i++]))); },
  plus: (a, b) => arith("+", a, b), minus: (a, b) => arith("-", a, b),
  mul: (a, b) => arith("*", a, b), div: (a, b) => arith("/", a, b), rem: (a, b) => arith("%", a, b),
};

export interface RegoInput { modules?: any[]; data?: any; input?: any; query: string; strict?: boolean }
export function rego(opts: RegoInput): string {
  const rules = new Map<string, Node[]>();
  for (const m of opts.modules ?? []) {
    const src = typeof m === "string" ? m : m.contents ?? m.content ?? m.module ?? "";
    const { pkg, rules: rs } = new Parser(src).parseModule();
    for (const r of rs) {
      const key = pkg ? `${pkg}.${r.name}` : r.name;
      rules.set(key, [...(rules.get(key) ?? []), r]);
    }
  }
  const ctx: Ctx = { data: opts.data ?? {}, input: opts.input, rules, memo: new Map(), busy: new Set(), pkg: "", locals: new Set() };
  const exprs = new Parser(opts.query).parseQuery();
  ctx.locals = collectLocals(exprs);
  const result: any[] = [];
  for (const env of evalBody(exprs, 0, new Map(), ctx)) {
    const bindings: any = {};
    for (const [k, v] of env) if (k !== "_") bindings[k] = canonical(v);
    const entry: any = { expressions: exprs.map((e) => ({ value: exprValue(e, env, ctx) })) };
    if (Object.keys(bindings).length) entry.bindings = bindings;
    result.push(entry);
  }
  return canonText({ result });
}
function exprValue(e: Node, env: Env, ctx: Ctx): any {
  // Best-effort expression value for the result set (OPA also emits text/location;
  // exact canonical shape is defined by the campaign DESIGN.md, not in the kit).
  try {
    if (e.t === "bin" && e.op === ":=") return canonical(env.get(e.l.name));
    if ((e.t === "bin" && ["==", "!=", "<", "<=", ">", ">=", "="].includes(e.op)) || e.t === "in2" || e.t === "not" || e.t === "someIn" || e.t === "every") return true;
    for (const [v] of evalTerm(e, env, ctx)) return canonical(v);
  } catch { /* fall through */ }
  return true;
}
export default rego;
