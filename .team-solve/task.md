---
system: constraint-logic-protocol
test-system: constraint-logic-protocol/tests
brief: ../lane-cl-stack-clp-cl0-5e8c/docs/capabilities/constraint-logic.md
---

# constraint-logic-protocol 0.1.0: the protocol

Implement `constraint-logic-protocol` 0.1.0 as the brief's section **"CL0 contract: constraint-logic-protocol 0.1.0, constraint-logic-backend-datalog 0.1.0"** says. Everything in that section is a locked decision; where it is silent, `tests/` and `tests/conformance/` decide. The sibling slice is `constraint-logic-backend-datalog` (its own repository and its own task): this slice does not evaluate programs, it hands them to a backend.

## The slice

In `src/`, in the package `constraint-logic-protocol`, using only what `logic-protocol` (0.9.0) and `optimize-protocol` (0.6.0) export:

- **Rules**: `parse-rule` and the readers; safety; what is refused and with which form.
- **Constrained facts**: variables, groundness, `constrained-fact=`, `constrained-fact<`, `canonical-fact`, `fact-covers-p`, `fact-bounds`, `fact-sample`.
- **The store**: `make-store`, `default-store`, the seven generic functions on `linear-store`, budgets, optimize-protocol's conditions passing through.
- **The analysis**: `open-positions`, `check-termination`.
- **Programs**: `make-program`, `assert-fact`, `retract-fact`, the readers, `query`, `holds-p`, `explain`, `why-not`; the checks before evaluation, atomic writes, `:termination :static`, the backend and store defaults.
- **Proofs and reasons**: `proof-base-facts`, `proof-rules` (the structures are there).
- **Conditions**: `use-backend`, `signal-budget-exceeded` (the condition types are there).

The package, its exports, the condition types, the classes, the structures of facts, proofs and reasons, and the generic functions of the backend side are in place. Every function with behaviour is a stub that signals `constraint-logic-protocol: not implemented: <name>` (the macro `define-stub` in `src/conditions.lisp`, to be deleted with the last stub). The file layout of `src/` is a suggestion.

**Only the public API of other systems.** No `pkg::name`, no `find-symbol`. Something missing from `logic-protocol` or `optimize-protocol` is reported, not worked around. Known: `optimize-protocol:infeasible-core` has no `:budget`, so `store-core` does not hand its budget on (the brief says so).

## Not edited

`tests/` (both directories), this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-protocol/tests` (Rove, 219 cases) is the specification of this slice. `asdf:test-system "constraint-logic-protocol"` runs it. It needs no constraint-logic backend: programs run on a stand-in backend defined in `tests/stand-in.lisp`, whose model is the base facts plus canned facts.

| File | Cases | What |
|---|---|---|
| `tests/stand-in.lisp` | 0 | helpers, the stand-in backend |
| `tests/rules.lisp` | 49 | reading, `:where` anywhere, safety, every refusal with its reason and form |
| `tests/facts.lisp`, `tests/store.lisp` | 74 | facts as data, equality and order, the canonical form, covering, bounds, samples; the store functions, budgets, conditions passing through |
| `tests/analysis.lisp`, `tests/programs.lisp` | 77 | open positions, the termination check; what the front functions check, hand to the backend and do with its answers |
| `tests/proofs.lisp`, `tests/conditions.lisp` | 19 | proof and reason data, the two summaries; condition types, readers, restarts |
| `tests/main.lisp` | 0 | `run-protocol-tests` |

`tests/conformance/` (90 cases) is the suite a backend runs on itself; it is loaded by this system's tests (they use its counting store) but run by the backend's tests. The protocol's functions are exercised there too (queries, covering, proofs replayed through `canonical-fact`), so a protocol that passes its own 219 cases can still fail the backend's run: the two slices are done when both suites pass.

- **Done** is `cl-repo test` passing in a fresh image: the 219 cases.

## Points the tests fix where the contract leaves room

- **The canonical form is exactly item 4 of the brief on top of `optimize-protocol:project`**: bounds first (`(>= v L)` then `(<= v U)`, per variable in first-occurrence order), then `problem-constraints` of the projected problem as they come. The expected lists in `tests/facts.lisp` and `tests/store.lisp` were computed with `optimize-backend-simplex` 0.3.0. Fixing and merging repeat the projection until nothing changes.
- **Two variables are always equal** also when no single equality says so: two inequalities, an eliminated variable, or the same expression of other variables (`canonical-merges-variables-that-are-always-equal`).
- **A fact without constraints is canonical as it is and asks no store** (the tests bind both backends to NIL); so does covering by a fact without constraints.
- **`constrained-fact<`** is checked as a strict total order on a sample, independent of names, with the rules of the brief for the tie on equal patterns.
- **The store's problem** declares the variables of the other argument too (the constraint asked about, the expression, the variables to project onto); `store-project` declares `variables` first, in the caller's order.
- **The stand-in backend** records every `backend-evaluate` call: rules (checked `rule` objects, `eq` to `program-rules`), canonical base facts, the store, `:budget`, `:budgeted`. A refused write must not reach it.
- **`explain`** hands the backend the model's own fact (`eq`), the first covering one in model order; `why-not` hands it the model, the rules, the atom and the store.
- **`query` with a store that cannot decide** (`query-with-a-store-that-cannot-decide`): the protocol signals `constraint-logic-budget-exceeded` with `:store` and the store's budget; `store-value` asks again.
- **Not pinned**: which sample `fact-sample` returns, the numbers of the two default budgets (finite integers), the texts of reports (non-empty).

## A choice that passes (not required)

The tests were written against a throwaway prototype, never committed (SBCL 2.6.11, Windows x86-64). Its choices: variables renamed `?0 ?1 …` by first occurrence for equality and order; `canonical-fact` as a loop (project, replace variables whose two bounds are equal, merge variables tied by a row `x - y = 0` or by two equality rows that differ only in those two variables, project again); `fact-covers-p` by matching the patterns and one `store-entails-p` per constraint of the general fact; open positions as a least fixed point over a table; recursive components from the relation graph of the rules; writes that build the new state aside and commit it after the backend returned.
