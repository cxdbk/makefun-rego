import { test } from "node:test";
import assert from "node:assert";
import { rego } from "./main.ts";
const q = (query: string, extra: any = {}) => JSON.parse(rego({ query, ...extra }));
const val = (query: string, extra: any = {}) => q(query, extra).result[0].expressions[0].value;
const binds = (query: string, extra: any = {}) => q(query, extra).result.map((r: any) => r.bindings);

test("literals, arithmetic, comparison", () => {
  assert.equal(val("1 + 2 * 3"), 7);
  assert.equal(val("x := 10 / 4"), 2.5);
  assert.equal(q("1 < 2").result.length, 1);
  assert.equal(q("1 == 2").result.length, 0); // undefined
  assert.equal(val('concat("-", ["a","b"])'), "a-b");
  assert.equal(val("count({3,1,2})"), 3);
  assert.deepEqual(val("sort([3,1,2])"), [1, 2, 3]);
});
test("input/data refs and iteration", () => {
  const input = { user: "alice", roles: ["admin", "dev"], n: 5 };
  assert.equal(val("input.user", { input }), "alice");
  assert.deepEqual(binds("x := input.roles[_]", { input }), [{ x: "admin" }, { x: "dev" }]);
  assert.deepEqual(binds("some r in input.roles; r == \"dev\"", { input }), [{ r: "dev" }]);
  assert.equal(val("data.limit", { data: { limit: 3 } }), 3);
  assert.equal(q("input.missing == 1", { input }).result.length, 0);
});
test("unification and destructuring", () => {
  assert.deepEqual(binds("[a, b] = [1, 2]"), [{ a: 1, b: 2 }]);
  assert.deepEqual(binds('{"k": v} = {"k": 9}'), [{ v: 9 }]);
  assert.deepEqual(binds("k, v in {\"a\": 1}"), [{ k: "a", v: 1 }]);
});
test("modules: complete, default, partial set/object, function", () => {
  const modules = [`
package authz
default allow := false
allow if { input.user == "alice" }
allow if { "admin" in input.roles }
greeting := concat(" ", ["hi", input.user]) if { allow }
names contains n if { some n in input.roles }
scores[k] := v if { some k, v in input.scores }
double(x) := x * 2
quad(x) := double(double(x))
`];
  const input = { user: "alice", roles: ["admin", "dev"], scores: { a: 1 } };
  assert.equal(val("data.authz.allow", { modules, input }), true);
  assert.equal(val("data.authz.greeting", { modules, input }), "hi alice");
  assert.deepEqual(val("data.authz.names", { modules, input }), ["admin", "dev"]);
  assert.deepEqual(val("data.authz.scores", { modules, input }), { a: 1 });
  assert.equal(val("data.authz.quad(3)", { modules, input }), 12);
  const bob = { user: "bob", roles: [], scores: {} };
  assert.equal(val("x := data.authz.allow", { modules, input: bob }), false);
  assert.equal(q("data.authz.allow", { modules, input: bob }).result.length, 0); // false expr = undefined
  assert.equal(q("data.authz.greeting", { modules, input: bob }).result.length, 0);
});
test("comprehensions, every, not, sets", () => {
  assert.deepEqual(val("[x * 2 | some x in [1,2,3]; x > 1]"), [4, 6]);
  assert.deepEqual(val("{x | some x in [1,1,2]}"), [1, 2]);
  assert.deepEqual(val('{"a": 1, "b": 2}'), { a: 1, b: 2 });
  assert.equal(q("every x in [2,4] { x % 2 == 0 }").result.length, 1);
  assert.equal(q("not 1 == 2").result.length, 1);
  assert.equal(q("not 1 == 1").result.length, 0);
});
test("conflict and parse errors throw RegoError", () => {
  const modules = ["package p\nx := 1\nx := 2"];
  assert.throws(() => rego({ modules, query: "data.p.x" }), /multiple outputs/);
  assert.throws(() => rego({ query: "1 +" }), /unexpected|expected/);
});
