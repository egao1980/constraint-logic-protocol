(defpackage #:constraint-logic-protocol
  (:nicknames #:stack-clp)
  (:use #:cl)
  (:local-nicknames (#:lp #:logic-protocol) (#:op #:optimize-protocol))
  (:export
   ;; rules
   #:rule #:parse-rule #:rule-form #:rule-head #:rule-body #:rule-constraints #:rule-variables
   #:rule-logic-rule #:negated-literal-p
   ;; constrained facts
   #:constrained-fact #:make-constrained-fact #:constrained-fact-pattern #:constrained-fact-constraints
   #:constrained-fact-variables #:constrained-fact-ground-p #:constrained-fact= #:constrained-fact<
   #:canonical-fact #:fact-covers-p #:fact-bounds #:fact-sample #:fact-size
   ;; the store
   #:store #:linear-store #:make-store #:store-backend #:store-budget
   #:*constraint-store* #:default-store #:*store-budget*
   #:store-satisfiable-p #:store-entails-p #:store-project #:store-subsumes-p
   #:store-bounds #:store-sample #:store-core
   ;; open positions and the termination check
   #:open-positions #:check-termination
   ;; programs
   #:*constraint-logic-backend* #:default-backend #:*constraint-logic-budget* #:*constraint-logic-size-limit*
   #:program #:make-program #:program-rules #:program-base-facts #:program-backend #:program-store
   #:program-facts #:program-complete-p #:program-steps #:program-termination
   #:assert-fact #:retract-fact #:query #:holds-p #:explain #:why-not
   ;; writes and deltas (CL1)
   #:update #:program-delta
   #:delta #:make-delta #:delta-added #:delta-removed #:delta-empty-p #:apply-delta
   #:constrained-fact-form #:delta-form
   ;; proofs and reasons
   #:proof #:make-proof #:proof-fact #:proof-rule #:proof-premises #:proof-bindings #:proof-constraints
   #:proof-negated #:proof-builtins #:proof-base-facts #:proof-rules
   #:make-why-not #:why-not-fact #:why-not-reasons
   #:reason #:make-reason #:reason-rule #:reason-kind #:reason-literal #:reason-index #:reason-core
   ;; conditions
   #:constraint-logic-error
   #:constraint-logic-syntax-error #:constraint-logic-syntax-error-form #:constraint-logic-syntax-error-reason
   #:constraint-logic-unsupported #:constraint-logic-unsupported-feature #:constraint-logic-unsupported-form
   #:constraint-logic-unbounded-recursion #:constraint-logic-unbounded-recursion-relations
   #:constraint-logic-no-backend
   #:constraint-logic-budget-exceeded #:constraint-logic-budget-exceeded-reason
   #:constraint-logic-budget-exceeded-budget
   #:constraint-logic-undecided #:constraint-logic-undecided-form #:constraint-logic-undecided-budget
   #:use-backend
   ;; the backend side
   #:constraint-logic-backend #:backend-capabilities #:backend-evaluate #:backend-facts
   #:backend-explain #:backend-why-not #:signal-budget-exceeded #:call-deciding
   #:backend-update
   #:store-zero-one-backend
   #:store-optimize
   #:fact-optimum
   #:query-optima
   #:query-best
   #:optimum
   #:optimum-answer
   #:optimum-solution
   #:optimum-atom
   #:optimum-form
   #:best-answer
   #:best-answer-solution
   #:best-answer-optima
   #:best-answer-undecided
   #:best-answer-complete-p
   #:best-answer-form
   #:store-solve))
