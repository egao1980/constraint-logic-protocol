# constraint-logic-protocol

Rules with linear constraints (constraint Datalog) for [cl-stack](https://github.com/egao1980/cl-stack), on `logic-protocol` and `optimize-protocol` (nickname `stack-clp`). A rule body may hold `(:where constraint…)` literals; a derived fact is a pattern with a set of linear constraints over its variables; a query answers with constraint sets, not with points. Exact rational arithmetic, no tolerance.

**Status:** 0.1.0 (slice CL0, Track L). Brief and the full contract: [cl-stack/docs/capabilities/constraint-logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/constraint-logic.md), section "CL0 contract". First backend: [`constraint-logic-backend-datalog`](https://github.com/egao1980/constraint-logic-backend-datalog).

```lisp
(asdf:load-system "constraint-logic-backend-datalog")   ; sets *constraint-logic-backend*
(use-package :constraint-logic-protocol)

(defvar *p*
  (make-program
   :rules '((rule (fits ?panel ?slot ?w) :-
              (min-width ?panel ?lo) (slot-width ?slot ?hi)
              (:where (<= ?lo ?w) (<= ?w ?hi))))
   :facts '((min-width nav 200) (min-width main 400)
            (slot-width left 320) (slot-width right 900))))

(query *p* '(fits nav left ?w))
;; => one constrained fact: (fits nav left ?w) with ((>= ?w 200) (<= ?w 320))
(holds-p *p* '(fits nav left 250))     ; => T, T (it holds; the answer is decided)
(why-not *p* '(fits nav left 400))     ; => a why-not whose core is (((<= 400 320) :rule 1)), and T
```

## Systems

- `constraint-logic-protocol`: rules, constrained facts and their canonical form, the store, the static termination check, programs, proofs and reasons, conditions, the backend protocol.
- `constraint-logic-protocol/conformance`: the Rove suite every backend runs on itself, `(constraint-logic-protocol/conformance:run-conformance backend)`. Its oracles are `logic-backend-datalog` and `optimize-backend-simplex`.
- `constraint-logic-protocol/tests`: the protocol's own tests, on a stand-in backend.

## License

MIT.
