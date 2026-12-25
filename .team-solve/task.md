---
system: constraint-logic-protocol
test-system: constraint-logic-protocol/tests
brief: ../lane-cl-stack-clp-cl3-7d2e/docs/capabilities/constraint-logic.md
---

# constraint-logic-protocol 0.3.0: integer and Boolean variables

Implement the protocol side of slice CL3 as the brief's section **"CL3 contract: constraint-logic-protocol 0.3.0, constraint-logic-backend-datalog 0.3.0"** says. Everything in that section is a locked decision; where it is silent, `tests/kinds.lisp`, `tests/kinds-store.lisp` and `tests/conformance/kinds.lisp` decide. The CL0 and CL1 contracts in the same brief stay in force. The sibling slice is `constraint-logic-backend-datalog` 0.3.0 (its own repository and task), which needs this one published first.

## The slice

In `src/`, in the package `constraint-logic-protocol`, using only what `logic-protocol` and `optimize-protocol` export:

- **Kinds as constraints**: `(:integer x)` and `(:boolean x)` wherever constraints are read; the checks and their conditions; kinds over constants decided on reading.
- **The canonical form** of a fact with integer variables: integers by declaration and by equality, exact elimination or the refusal `:integer-elimination`, emptiness over the integer points, the two attained bounds of every integer variable always written, the written order.
- **The store**: `linear-store` answers every store function over the integer points, exact or undecided; `store-project` with the same elimination law; `store-core` is `optimize-protocol:infeasible-core` with `:budget`, the store's budget.
- **Covering** with the kind check, and `holds-p`.
- **The zero-one backend**: `make-store :zero-one-backend`, `store-zero-one-backend`, and the routing rule.
- **`store-optimize` and `fact-optimum`**: the backend's solution, untouched, over variables named without the question mark (`x` for `?x`, same package, first-occurrence order), so that `optimize-protocol/acceptance:judge` reads it.

**optimize-protocol floor.** `store-core` needs `infeasible-core :budget`, which optimize-protocol 0.7.1 does not have. It comes with the optimize-protocol release the coordinator names (placeholder: 0.8.0); raise the floor in the `.asd` to it. Do not write a deletion loop over `store-satisfiable-p` in this protocol, and do not wrap a backend to smuggle the budget in: the gap is closed in optimize-protocol. Until that release is in your registry the `store-core` cases on integer problems cannot pass; say so and stop there rather than work around it.

In place: the exports `store-zero-one-backend`, `store-optimize`, `fact-optimum`; `make-store` takes `:zero-one-backend` and signals `not implemented` when one is given; `src/kinds.lisp`, in which every new function is a stub that signals `constraint-logic-protocol: not implemented: <name>`. Kind declarations are still refused as malformed constraints by 0.2.0's reader, which is why many new cases fail on a `constraint-logic-syntax-error` today. The test systems depend on `optimize-protocol/sat`, `sat-protocol` and `sat-backend-cdcl`, and `constraint-logic-protocol/tests` on `optimize-protocol/acceptance`; the main system depends on none of them and must not. The file layout of `src/` is a suggestion.

**Only the public API of other systems.** No `pkg::name`, no `find-symbol`. Something missing from `logic-protocol` or `optimize-protocol` is reported, not worked around.

The version bump to 0.3.0 (three systems), the README and the docstrings are yours. Every exported function needs a docstring: a sealed case checks it.

## Not edited

`tests/` (both directories), this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-protocol/tests` (Rove): 420 cases, 352 from CL0 and CL1 and 68 new. `asdf:test-system "constraint-logic-protocol"` runs it. Today 351 pass and 69 fail: the 68 new ones on a stub, on 0.2.0's refusal of a kind declaration or on their own assertion, and `the-systems-are-0-3-0` until the version is bumped.

| File | Cases | What |
|---|---|---|
| `tests/kinds.lisp` | 37 | reading kinds and every refusal; kinds over constants; the static checks; the canonical form (attained bounds, one value, no integer point, Booleans, integers by equality, real and integer variables together, exact elimination, the four refusals, two forms for one set, idempotence); what it asks (the 0.2.0 counts without kinds, at most 1 + 2k searches); budgets and stopped searches; covering and its one incomplete case; programs on the stand-in: base facts, `query`, `holds-p`, an undecided store, the delta. Also `scripted-optimize-backend`, an optimize-protocol backend whose integer searches answer what the test says |
| `tests/kinds-store.lisp` | 31 | each store function over the integer points, decided and undecided; a stopped search as a witness; cores and a core under a budget; projection against the oracle; `store-optimize` and `fact-optimum` (`:optimal`, `:feasible` with bound and gap, the backend's object returned, the names without the question mark); acceptance: a stopped search and a proven optimum judged by the default criteria, `*bounded-criteria*`, loose and strict gap purposes and the goal `(:status :optimal)`; the zero-one rule with counts; the same answers with and without a zero-one backend |
| `tests/conformance/kinds.lisp` | 62 | run by a backend: programs with kinds against a brute-force oracle on a half-integer grid, on both stores; a schedule with integer slots and a Boolean choice; why-not with kinds; the cost of a join; routing; generated programs; the CL1 oracle on writes |

The conformance suite is loaded by this system's tests and run by the backend's. It has 433 cases now (371 + 62), about 15 s on `constraint-logic-backend-datalog` 0.2.0. With a correct protocol 431 pass on that backend; the two why-not cases are the backend's slice. The two slices are done when both suites pass.

- **Done** is `cl-repo test` passing in a fresh image: the 420 cases.

## Approved by the session coordinator (a pure version pin)

The sealed CL1 case `the-systems-are-0-2-0` in `tests/review2.lisp` is now `the-systems-are-0-3-0` and expects "0.3.0" of the three systems. The bump is yours.

## Points the tests fix where the contract leaves room

- **Carriers of conditions**: a malformed kind carries the rule in `parse-rule` and the constraint list elsewhere; a non-finite number is `:non-linear` with the declaration; `:integer-elimination` carries the constraints as given, from `canonical-fact` and from `store-project`.
- **Emptiness comes before elimination**: a set with no integer point is `:infeasible` also when its elimination would be refused.
- **Kinds over constants ask no store**; what is left with no integer variable takes the CL0 path with the CL0 number of store calls.
- **Bounds are searched over the constraints as given**, not over the projected ones, so every declaration and every 0-1 bound is in the question (this is what makes a question 0-1).
- **The written order**: declarations, then for each variable its lower and upper bound, then the other rows. The rows of several variables are those CL0's projection writes over the relaxation with the bounds.
- **`store-entails-p`**: the relaxation first, with no search when it entails; then one maximising search for the violation; evidence NIL when the search proved it.
- **`store-bounds`** is `:budget` when either side is not proven; the canonical form then is `:budget` too.
- **`store-core`**: declarations are never members; positions are those of the list given; a declaration over a constant that does not hold gives `NIL, T`; it never asks the zero-one backend. Under a budget the tests pin only the law: the values return, the core is proven empty, it holds the row the test names, and budget 0 gives `NIL, NIL`. No case counts its questions.
- **`store-optimize` names**: the scripted backend of the tests answers with `((x . 3) (y . 1))` and sees the objective `(:maximize (+ x y))`. Only these two functions rename; the searches inside the other store functions are not pinned to either naming, and the scripted witnesses for them use the `?` names because that is what the prototype's searches used. If your internal searches rename too, those scripted cases fail: keep the internal searches on the logic variables.
- **`store-project`**: `(:integer v)` for each variable kept first, in the order of `variables`; what cannot hold is `((<= 0 -1)) :infeasible` as in CL0.
- **Routing**: only a `solve` of a problem that requires `:integer` goes to the zero-one backend, and the tests count `backend-solve` calls by `problem-requirements`. The relaxation questions (`entails-p`, `implied-bounds`, `project`, a `solve` without kinds) stay on the exact backend.
- **The budget** of a call, or the store's, is the `:budget` of each search.
- **`store-optimize`** returns the object `optimize-protocol:solve` returned (`eq`).
- **Not pinned**: the point of a sample or of an optimum when several are best; which rows a core keeps under a budget beyond those the test names; the exact number of searches below the bound.

## A choice that passes (not required)

The tests were written against a throwaway prototype, never committed (SBCL 2.6.11, Windows x86-64). One analysis of a constraint list gives its rows, its integer variables (declared, then by equality to a fixpoint), its Booleans and whether a declaration over a constant failed. An integer question builds an optimize-protocol problem whose variables carry `:kind :integer` (or `:boolean` for all of them when it goes to the zero-one backend) and calls `solve`; satisfiability, the two bounds, the violation search of entailment and `store-optimize` are that one function with different objectives (`store-optimize` renames the variables first). Elimination normalises rows over integers (coprime coefficients, rounded right-hand side) before each test of the unit rule. The canonical form asks emptiness, projects, asks two bounds per pattern variable, and then runs CL0's loop for fixed and equal variables on the rows with the bounds.

## What is hard

- **Normalising a row** flips nothing: divide by the positive gcd. A negative divisor turned `>=` rows around in the prototype and the oracle caught it.
- **An unbounded ray**: when the violation search of entailment is `:unbounded`, an integer point that violates still has to be given as evidence.
- **`infeasible-core` in optimize-protocol 0.7.1 takes no budget** and may not return on an integer problem. See "optimize-protocol floor" above: the fix is optimize-protocol's. (The prototype, which predates that ruling, handed it a delegating backend that passed the store's budget on; that is not the way to build it.)
- **Proof replay**: the sealed conformance helper ties a premise's variables to the rule's with equalities over undeclared variables. Integers by equality and elimination by a defining equality (brief, items 8 and 9) are what lets those steps through.

Five wrong variants of the prototype were run against the suites; each is caught: relaxation bounds in the canonical form (11 protocol cases, 10 conformance cases), emptiness by the relaxation (10 protocol cases), covering without the kind check (5 and 20), elimination without the unit rule's test (4 and 1), no routing to the zero-one backend (6 and 1).
