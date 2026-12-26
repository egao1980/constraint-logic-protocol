# constraint-logic-protocol

Rules with linear constraints (constraint Datalog) for [cl-stack](https://github.com/egao1980/cl-stack), on `logic-protocol` and `optimize-protocol` (nickname `stack-clp`). A rule body may hold `(:where constraint…)` literals; a derived fact is a pattern with a set of linear constraints over its variables; a query answers with constraint sets, not with points. Exact rational arithmetic, no tolerance.

**Status:** 0.4.0 (slices CL0 to CL3, Track L). Brief and the full contract: [cl-stack/docs/capabilities/constraint-logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/constraint-logic.md), sections "CL0 contract" to "CL3 contract". First backend: [`constraint-logic-backend-datalog`](https://github.com/egao1980/constraint-logic-backend-datalog).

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

- `constraint-logic-protocol`: rules, constrained facts and their canonical form, the store, the static termination check, programs, optimisation in queries, proofs and reasons, conditions, the backend protocol.
- `constraint-logic-protocol/conformance`: the Rove suite every backend runs on itself, `(constraint-logic-protocol/conformance:run-conformance backend)`. Its oracles are `logic-backend-datalog` and `optimize-backend-simplex`.
- `constraint-logic-protocol/tests`: the protocol's own tests, on a stand-in backend.

## Updates and deltas

`update` removes and adds base facts in one write, evaluated once, and returns what changed in the model:

```lisp
(update *p* :retract '((slot-width left 320))
            :assert '((slot-width left 450)))
;; => a delta, and T (the program is complete)
(delta-form (program-delta *p*))       ; the same delta as a plain list
;; => (:added ((:constrained (fits main left ?w) (>= ?w 400) (<= ?w 450))
;;             (:constrained (fits nav left ?w) (>= ?w 200) (<= ?w 450))
;;             (slot-width left 450))
;;     :removed ((:constrained (fits nav left ?w) (>= ?w 200) (<= ?w 320))
;;               (slot-width left 320)))
```

- `:assert` and `:retract` are lists of fact forms as `:facts` takes them. A fact in both is a base fact afterwards. A write that changes no base fact evaluates nothing and has an empty delta.
- Every element is checked as `assert-fact` checks its fact, with the element as the form of the condition. A list that is no proper list is a `constraint-logic-syntax-error`, `:malformed`, with the list as the form. A fact to retract that cannot hold is no error. The conditions and restarts are those of `assert-fact`.
- A circular list is refused as `:malformed` too (new in 0.2.0: the check of 0.1.1 did not return on one).
- A write is atomic: when it is refused, signals an error or is left by a non-local exit, the program and its delta are as before.
- `program-delta` is the delta of the last write that returned, also after `assert-fact` and `retract-fact`; after `make-program` it has the whole model as added.
- A delta is immutable data: `delta-added` and `delta-removed` are sorted lists of constrained facts, `delta-empty-p` tests for none, `(apply-delta facts-before delta)` gives the facts after. A fact that widens is one removed and one added. `constrained-fact-form` and `delta-form` give plain lists that `:facts` and `update` read back.
- For backends: one that lists `:incremental` in `backend-capabilities` has a method on `backend-update`, which is given the model before and the base facts added and removed. It is called when the program is complete; otherwise the program is evaluated from nothing by `backend-evaluate`. It must not change the model it was given. Its fourth value is the delta, or NIL: then the protocol takes the difference of the two models.

## Integer and Boolean variables

A kind is a constraint, `(:integer x)` or `(:boolean x)`, written wherever constraints are written. `(:boolean x)` means `(:integer x) (>= x 0) (<= x 1)`. A variable without a kind is real.

```lisp
(canonical-fact '(slot ?t) '((:integer ?t) (>= (* 2 ?t) 1) (<= (* 2 ?t) 7)))
;; => (slot ?t) with ((:integer ?t) (>= ?t 1) (<= ?t 3)), and :FACT
(canonical-fact '(slot ?t) '((:integer ?t) (>= (* 2 ?t) 1) (<= (* 2 ?t) 1)))
;; => NIL, :INFEASIBLE: t = 1/2 is the only point
```

- Every question of the store is answered over the integer points, exactly, or it is undecided within the budget (`decided-p` NIL, or `:budget`). A point from a stopped search is a witness; nothing is rounded and there is no tolerance. With an integer variable that has no bound a search may not end on its own: the budget stops it.
- A kind over a constant is decided on reading, without a store. A malformed kind is `:malformed`, a number that is not a finite real `:non-linear`.
- An equality passes the kind on: with `?x` an integer, `(= ?y (+ ?x 1))` makes `?y` one.
- **The canonical form** has `(:integer v)` for each integer variable first (a Boolean is an integer with the bounds 0 and 1), then the least and the greatest value each takes, then the rows of several variables. These rows are those of the relaxation, so two canonical facts may differ and have the same ground atoms (`2x + 2y <= 5` and `x + y <= 2` over non-negative integers); these two cover each other.
- Two variables are merged when they are equal in the relaxation. Two that are equal at every integer point only (`2x - 2y <= 1` and `2y - 2x <= 1`) stay two, and `(p ?x ?x)` then does not cover `(p ?x ?y)`: a model may keep a fact beside one with the same ground atoms.
- The canonical form of a canonical fact is itself when its searches end. With an integer variable that has no bound, reading a fact back (`:facts`, `update`) may be undecided within the budget.
- **Refused:** a variable that is not in the pattern is eliminated exactly, or `constraint-logic-unsupported` is signalled with the feature `:integer-elimination` and the constraints. `(= ?x (* 2 ?y))` with `?y` an integer that is left out says that `?x` is even, which no list of linear constraints says. `store-project` refuses the same.
- `fact-covers-p`: an integer variable of the general fact must fall on an integer or on an integer variable of the specific one. A real variable that takes integers only for another reason (`2 <= x <= 2`) is not accepted. A true answer is always right; a false one may be about two facts with the same ground atoms, for this reason or because equal variables were not merged.
- `store-core` under a budget may keep a constraint that is not needed; kind declarations are never members. A core of constraints that declare no kind is asked without a budget, as in 0.2.0, also when the caller gives one.

`fact-optimum` and `store-optimize` minimise or maximise a linear expression and return the optimize-protocol solution as the backend gave it: `:optimal`, or `:feasible` with `solution-bound` and `solution-gap` when the search was stopped with a point, or `:infeasible`, `:unbounded`, `:budget`. Its variables are named without the question mark (`x` for `?x`), so `optimize-protocol/acceptance` can judge whether a stopped search is good enough. The variable `?nil` and an uninterned variable cannot be used in the two functions, because they have no such name, and `??x` becomes `?x`, which acceptance cannot judge.

```lisp
(defvar *load* (make-constrained-fact '(load ?x ?y)
                 '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5))))
(defvar *best* (fact-optimum *load* :maximize '(+ ?x ?y) :budget 100))
(optimize-protocol:solution-objective *best*)                       ; => 2
(optimize-protocol/acceptance:judgement-accepted-p
 (optimize-protocol/acceptance:judge *best* :facts '((:at-most :gap 0 1))))   ; => T
```

A store may have a second optimize-protocol backend for 0-1 searches, for example the SAT bridge. It is asked the integer searches whose variables are all kept within 0 and 1 by `:boolean` or by their own rows, and nothing else; the answers do not depend on it. This system does not load it:

```lisp
(asdf:load-system "optimize-protocol/sat")
(make-store :zero-one-backend (make-instance 'optimize-protocol/sat:sat-bridge-backend))
```

## Optimisation in queries, and strengths

An objective is asked of each answer or of the whole relation. On the program `*p*` above:

```lisp
;; how wide can each panel be in each slot?
(mapcar #'optimum-atom (query-optima *p* '(fits ?panel ?slot ?w) '(:maximize ?w)))
;; => ((fits main right 900) (fits nav left 320) (fits nav right 900))

;; which panel in which slot is widest?
(defvar *widest* (query-best *p* '(fits ?panel ?slot ?w) '(:maximize ?w)))
(optimize-protocol:solution-status (best-answer-solution *widest*))   ; => :OPTIMAL
(mapcar #'optimum-atom (best-answer-optima *widest*))
;; => ((fits main right 900) (fits nav right 900)): the ties
```

A soft constraint has an id and a strength, and it ranks the answers. It removes none; that is what `:where` does. The violations of each level are minimised, strongest level first, then comes the objective, which may be NIL when there is a soft constraint.

```lisp
(defvar *near*
  (query-best *p* '(fits ?panel ?slot ?w) '(:maximize ?w)
              :soft '((:constraint wide (>= ?w 350) :strength :strong)
                      (:constraint narrow (<= ?w 300) :strength :weak))))
(mapcar #'optimum-atom (best-answer-optima *near*))                     ; => ((fits nav right 350))
(optimize-protocol:solution-violations (best-answer-solution *near*))   ; => ((narrow . 50))
```

- A strength is a level or `(level weight)`. `:levels` names the levels, strongest first; the default is `(:strong :medium :weak)`. `fact-optimum` takes `:soft` and `:levels` too. A strength belongs to the question, not to a rule or a fact.
- `optimum-solution` is the optimize-protocol solution as the backend gave it, for that answer only. `best-answer-solution` is the solution of the relation, and its status, bound and gap are the relation's.
- **What is proven.** `:optimal` and `:unbounded` are proven of the relation. `:feasible` is the best point known: a search stopped at its budget, or an answer may be missing, and that might hold something better. So a program that stopped at its budget has an `:optimal` best only when nothing can be better than it, as when every level is at 0 and there is no objective. A solution that is not exact proves nothing. `:infeasible` means that there is certainly no answer with numbers where the question needs them, `:budget` that no point is known.
- `best-answer-undecided` has the optima that are not proven and might beat or equal the best. An `:optimal` best with undecided optima has a proven value, and the list of ties may lack one. `best-answer-complete-p` is the second value of `query`.
- The bound is there only with an objective, no soft constraint, a complete query and a bound of every unproven answer.
- An `:unbounded` solution has no point, so its violations are NIL also when a soft constraint cannot hold; ask with the objective NIL to see them. An unbounded answer under soft constraints is asked that by `query-best` too, to compare it with the others. When such an answer is the best known and that is not proven, the solution is `:feasible` at the point of that second question. It is a point of the answer, not its best.
- `:budget`, or the store's, is that of each search. A search that it stops is an optimum with a status, not a `:store` signal.
- An answer with a symbol or a string where the objective or a soft constraint needs a number is left out. A ground answer asks no optimize backend.
- `optimum-form` and `best-answer-form` give plain lists that read back. A write does not change an optimum that was handed out; ask again.

There is no tolerance here. Whether an answer is good enough is the caller's to say, with `optimize-protocol/acceptance`:

```lisp
(optimize-protocol/acceptance:judgement-accepted-p
 (optimize-protocol/acceptance:judge (best-answer-solution *widest*) :facts '((:at-most :gap 0 1))))   ; => T
```

**Refused**, before any answer is computed:

- `:malformed`: an objective that is not `(:minimize e)` or `(:maximize e)`, NIL without a soft constraint, and a malformed soft constraint or `:levels`. The strength `:required` is refused: that is a `:where`.
- `:non-linear`: an expression or a relation that is not linear over the variables of the pattern.
- `constraint-logic-unsupported` with the feature `:strict-inequality`, or `:variable-name` for a variable of the pattern that has no name of its own without the question mark: `?nil`, `??x`, an uninterned one, and the second of `a::?x` and `b::?x` when both give the same symbol.

`store-solve` is the one question behind this. A store of your own that has only `store-optimize` answers objectives; for soft constraints it signals `constraint-logic-unsupported` with the feature `:strengths`, once an answer is asked, until it has a method on `store-solve`.

## 0.1.1

- `not` and the built-in operators are read by the name of the symbol, in any package, as logic-protocol reads them: `(:not atom)` is a negation and `(:<= a b)` the comparison. `rule-body` is normalised: a negation is `(cl:not atom)` and a built-in has its `cl` operator. `rule-form` stays as given.
- The built-ins have logic-protocol's meaning: `=` and `/=` compare any two constants; `<`, `<=`, `>`, `>=` hold between two rationals (by value) and between two strings (`string<`, case-sensitive); no other pair is ordered.
- `*constraint-logic-size-limit*` (1024 bits; NIL for none) and `fact-size`: a backend that derives a fact with a larger number signals `constraint-logic-budget-exceeded` with the new reason `:size`; `(store-value n)` gives a new limit, and not handled the evaluation stops, incomplete. The step budget alone does not bound a program whose coefficients are squared at every step.
- `why-not` and `explain` return NIL, NIL when the backend could not decide the why-not (`backend-why-not` returns NIL, NIL). A reason has the new kind `:incomplete`: on a program that is not complete, the rule would derive the atom from what was derived.
- For backends: `rule-logic-rule` (what `logic-protocol:stratify` takes), `negated-literal-p`, `call-deciding` (a store question under the `:store` budget condition).

## License

MIT.
