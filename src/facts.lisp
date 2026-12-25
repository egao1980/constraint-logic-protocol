(in-package #:constraint-logic-protocol)

;;; Constrained facts: a pattern and a list of constraints over its variables. Immutable data.

(defstruct (constrained-fact (:constructor make-constrained-fact (pattern constraints))
                             (:copier nil)
                             (:predicate nil))
  "A pattern (an atom whose arguments are constants and variables) and a list of constraints.
MAKE-CONSTRAINED-FACT checks nothing and asks no store: it is for backends and tests."
  (pattern nil :read-only t)
  (constraints nil :read-only t))

(defmethod print-object ((fact constrained-fact) stream)
  (print-unreadable-object (fact stream :type t)
    (format stream "~S~@[ where ~{~S~^ ~}~]"
            (constrained-fact-pattern fact) (constrained-fact-constraints fact))))

(define-stub constrained-fact-variables (fact)
  "The variables of FACT's pattern, by first occurrence.")

(define-stub constrained-fact-ground-p (fact)
  "True when FACT's pattern has no variable.")

(define-stub constrained-fact= (a b)
  "True when A and B are the same fact up to the names of their variables.")

(define-stub constrained-fact< (a b)
  "A total order on constrained facts that does not depend on the names of the variables.")

(define-stub canonical-fact (pattern constraints &key store budget)
  "The canonical constrained fact of PATTERN under CONSTRAINTS, and :FACT; or NIL and :INFEASIBLE or :BUDGET.")

(define-stub fact-covers-p (general specific &key store budget)
  "Is every ground atom of the canonical fact SPECIFIC one of GENERAL? Second value: whether it was decided.")

(define-stub fact-bounds (fact expression &key store budget)
  "The least and the greatest value of the linear EXPRESSION over FACT's variables (NIL for a side that is not
bounded), and the status :BOUNDS or :BUDGET.")

(define-stub fact-sample (fact &key store budget)
  "One ground atom of FACT and :SAMPLE; or NIL and :BUDGET.")
