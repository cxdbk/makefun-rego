# Rego subset skeleton (local only, NOT a submission)

The real make.fun spec-rego entry is a one-file `DESK.json`; the work is
submitted leaf-by-leaf as plain JS files (`src/index.js` entry) against the
campaign repository head. This `main.ts` is only a local feasibility proof.

Implemented: lexer/parser, query + module rules (complete/default/partial
set/partial object/functions), unification & destructuring, iteration over
refs, `some`/`every`/`not`/`in`, comprehensions, sets, ~30 builtins,
canonical JSON result text. Test: `node --test main.test.ts` (6/6 pass).

Not implemented: `else`, `with`, import aliases, type checking / strict mode,
exact OPA error codes/messages/locations, most builtins, safety analysis.
Before any real leaf: get DESIGN.md + design/dag.json + current head +
whether G01 has landed (not in the kit), then port into the leaf's own files
under the quality gate (≤300 lines/file, complexity ≤20, no Node globals).
