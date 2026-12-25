---
system: constraint-logic-protocol
test-system: constraint-logic-protocol/tests
brief: ../lane-cl-stack-clp-cl1-4b7d/docs/capabilities/constraint-logic.md
---

# constraint-logic-protocol 0.2.0: one write and its delta

Implement the protocol side of slice CL1 as the brief's section **"CL1 contract: constraint-logic-protocol 0.2.0, constraint-logic-backend-datalog 0.2.0"** says. Everything in that section is a locked decision; where it is silent, `tests/update.lisp` and `tests/conformance/update.lisp` decide. The CL0 contract in the same brief stays in force. The sibling slice is `constraint-logic-backend-datalog` 0.2.0 (its own repository and task), which needs this one published first.

## The slice

In `src/`, in the package `constraint-logic-protocol`, using only what `logic-protocol` and `optimize-protocol` export:

- **`update`**: retract, then assert, one evaluation; the checks of `assert-fact` on every element; a write that changes no base fact evaluates nothing.
- **Deltas**: `make-delta`, `delta-empty-p`, `apply-delta`, `delta-form`, `constrained-fact-form`, `program-delta` (also after `make-program`, `assert-fact` and `retract-fact`).
- **The backend side**: `backend-update` is called when the backend lists `:incremental` and the program is complete, `backend-evaluate` otherwise; the delta a backend returns is used, and without one the protocol takes the difference of the two models.

In place: the exports, the structure `delta` with its two readers, the generic function `backend-update`, and `src/update.lisp`, in which every new function is a stub that signals `constraint-logic-protocol: not implemented: <name>`. `assert-fact` and `retract-fact` are as in 0.1.1 and do not set a delta yet. The file layout of `src/` is a suggestion.

**Only the public API of other systems.** No `pkg::name`, no `find-symbol`. Something missing from `logic-protocol` or `optimize-protocol` is reported, not worked around.

The version bump to 0.2.0 (three systems), the README and the docstrings are yours. Every exported function needs a docstring: a sealed case checks it.

## Not edited

`tests/` (both directories), this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-protocol/tests` (Rove): 352 cases, 287 from CL0 and 65 new. `asdf:test-system "constraint-logic-protocol"` runs it. Today the 287 pass and the 65 fail, on a stub or on their own assertion.

| File | Cases | What |
|---|---|---|
| `tests/stand-in.lisp` | 0 | added: `scripted-stand-in`, a stand-in backend with scripted models that can list `:incremental` and records every `backend-update` call |
| `tests/update.lisp` | 65 | deltas as data and their forms; `update`: order, forms of facts, canonical base facts, duplicates, the budget, every refusal with its reason and form (15 rows), the whole-program checks, `:termination :static`, an undecided base fact; writes that change nothing (8 rows); `program-delta` after each kind of write; the delta law on the stand-in; which backend function is called and with what; errors and non-local exits leave the program as it was |
| `tests/conformance/update.lisp` | 241 | run by a backend: every write compared with a program made from nothing; 21 fixed cases and 220 generated sequences of 6 writes |

The conformance suite is loaded by this system's tests and run by the backend's. It has 363 cases now (122 + 241), about 6 to 9 s on `constraint-logic-backend-datalog` 0.1.0, which does not list `:incremental`: with a correct protocol all 363 pass on it. The two slices are done when both suites pass.

- **Done** is `cl-repo test` passing in a fresh image: the 352 cases. One sealed CL0 case cannot pass after the bump, see below.

## Open with the owner

`tests/review2.lisp`, `the-systems-are-0-1-1`, expects the version "0.1.1" of the three systems and fails at the bump to 0.2.0. It is not yours to edit. Until the owner decides, leave the version at 0.1.1 and say so in the ledger; the bump is then one commit.

## Points the tests fix where the contract leaves room

- **Order of base facts**: the old ones without those retracted, then those asserted that were not there, in the order given. A fact in both lists stays where it was.
- **"Changes no base fact"** is judged on the sets under `constrained-fact=`: such a write calls no backend function, leaves steps and completeness, and sets an empty delta.
- **`asserted` and `retracted`** handed to `backend-update` are the facts actually added and removed, canonical; `base-facts` are all of them after the write; `budgeted` is of the new program.
- **The checks come first**: a refused write reaches no backend function.
- **The delta a backend returns is the program's** (`eq`). A backend that returns NIL as the fourth value gets the difference; so does every `backend-evaluate`.
- **The facts before a write** are read before the backend is called.
- **`make-delta`** sorts copies and does not change its arguments; `apply-delta` adds no fact twice.
- **Conditions**: `update` reports the element as the form; a list that is no proper list is `:malformed` with the list. `assert-fact` and `retract-fact` keep their 0.1.1 forms.
- **Not pinned**: which of several wrong elements of one update is reported.

## A choice that passes (not required)

The tests were written against a throwaway prototype, never committed (SBCL 2.6.11, Windows x86-64): one internal function for every write that computes the new base facts, returns early with an empty delta when nothing changed, runs the checks of the whole program, reads the facts before, calls `backend-update` or `backend-evaluate`, and commits the new state and the delta together after the backend returned; `assert-fact`, `retract-fact` and `update` all go through it; the delta is kept beside the program's state.

## What is hard

Atomicity with an incremental backend: the state and the delta are replaced only after the backend returned, and the model before must still be the program's when the write is left by a signal. The budget tests of the conformance suite accept both ways a backend may charge a write.
