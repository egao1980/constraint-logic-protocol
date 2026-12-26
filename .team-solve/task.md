---
system: constraint-logic-protocol
test-system: constraint-logic-protocol/tests
brief: ../lane-cl-stack-clp-cl2-6a1f/docs/capabilities/constraint-logic.md
---

# constraint-logic-protocol 0.4.0: optimisation in queries, and strengths

Implement the protocol side of slice CL2 as the brief's section **"CL2 contract: constraint-logic-protocol 0.4.0, constraint-logic-backend-datalog 0.4.0"** says. Everything in that section is a locked decision; where it is silent, `tests/optima.lisp` and `tests/conformance/optima.lisp` decide. The CL0, CL1 and CL3 contracts in the same brief stay in force. The sibling slice, `constraint-logic-backend-datalog` 0.4.0, only raises its floor and needs this one published first.

## The slice

In `src/`, in the package `constraint-logic-protocol`, using only what `logic-protocol` and `optimize-protocol` export:

- **`store-solve`**: the generic function, its default method (`store-optimize` or `:strengths`), the method of `linear-store` with soft constraints on the exact backend. `store-optimize` and its methods stay as they are.
- **`fact-optimum`** takes `:soft` and `:levels`.
- **`query-optima`** and the `optimum`: the checks before any answer is computed, answers with a non-number left out, a ground answer with no backend, `optimum-atom`, `optimum-form`.
- **`query-best`** and the `best-answer`: the lexicographic optimum over the relation, what is proven, the bound, ties, undecided, unbounded answers with strengths, `best-answer-form`.

In place: the exports, the `.asd` components, and `src/optima.lisp` with stubs that signal `constraint-logic-protocol: not implemented: <name>`. `fact-optimum` does not take the new keys yet. The file layout of `src/` is a suggestion.

The version bump to 0.4.0 (three systems), the README and the docstrings are yours. Every exported function needs a docstring, struct readers included: a sealed case checks it. The floor of `optimize-protocol` stays 0.8.0. The main system gets no new dependency, `optimize-protocol/acceptance` in particular.

**Only the public API of other systems.** Something missing from `optimize-protocol` is reported, not worked around.

## Not edited

`tests/` (both directories), this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-protocol/tests` (Rove): 533 cases, 432 from before and 101 new in `tests/optima.lisp`. Today 430 pass and 103 fail: the new ones on a stub or on the unknown key `:soft`, `the-systems-are-0-4-0` until the version is bumped, and the docstring case on the undocumented stubs.

| File | What |
|---|---|
| `tests/optima.lisp` | what the protocol decides, on the stand-in backend, whose model is its base facts: order, names and atoms; every refusal, with and without answers; ground answers; scripted searches that end early (`objective-backend` scripts an optimisation by the lower end of its variable); the best of a relation with what is proven, ties, undecided, incomplete and unbounded; acceptance; strengths; `store-solve`, `fact-optimum`; routing; the forms |
| `tests/conformance/optima.lisp` | run by a backend: brute force over a grid of points, real widths and integer slots, fixed and generated questions; writes; a stopped program; `explain` of an optimum |

- **Done** is `cl-repo test` passing in a fresh image: the 533 cases; and the conformance suite (505 cases, 72 of them new) passing on `constraint-logic-backend-datalog` (load `constraint-logic-protocol/conformance`, set its `*backend*` to an instance of the backend's class, run the suite of its package).

## Approved by the session coordinator (a pure version pin, not the owner's)

The sealed case `the-systems-are-0-3-0` in `tests/review2.lisp` is now `the-systems-are-0-4-0` and expects "0.4.0" of the three systems.

## Points the tests fix where the contract leaves room

- The carriers of the conditions are those of item 5; a `:strict-inequality` carries the relation, not the soft element.
- Refusals come before any optimisation, also on a program with no answers.
- The variables of an optimisation have plain names (no question mark): the scripted backend tells it from the store's own questions by that.
- The budget of a question is the `:budget` of every search it makes.
- With no soft constraint `store-solve` on a `linear-store` is `store-optimize`, so the zero-one routing of CL3 stays.

## What is hard

- **A solution of one answer is not one of the relation**: the status, bound and gap of `best-answer-solution` are the relation's.
- **`make-solution`** wants a value for each variable of its problem. The second question about an unbounded answer (soft constraints, no objective) may not mention a variable the objective has.
- **Exactness**: a point from an inexact solution can be the best known, its bound and its `:optimal` prove nothing.
- **An unproven answer with a bound equal to the best** leaves the best `:optimal` and is still listed as undecided.

The tests were written against a throwaway prototype, never committed. Seven wrong variants of it were run against both suites and each is caught: a tie with an unproven answer not listed, no best without a complete program even where nothing can be better, unproven answers ignored, inexact solutions trusted, the bound of one answer handed out as the relation's, one tie only, an unbounded answer always best.
