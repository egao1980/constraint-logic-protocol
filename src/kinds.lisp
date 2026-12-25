(in-package #:constraint-logic-protocol)

;;; CL3: integer and Boolean variables. The contract is the brief's section "CL3 contract" and tests/kinds.lisp,
;;; tests/kinds-store.lisp and tests/conformance/kinds.lisp. Every function here is a stub; the kinds themselves,
;;; (:integer v) and (:boolean v) among constraints, are read by nothing yet.

(defgeneric store-zero-one-backend (store)
  (:documentation "The optimize-protocol backend STORE asks its 0-1 integer searches, or NIL."))

(defmethod store-zero-one-backend ((store linear-store))
  (error "constraint-logic-protocol: not implemented: ~a" 'store-zero-one-backend))

(defgeneric store-optimize (store constraints sense expression &key budget)
  (:documentation "The optimize-protocol solution of minimising or maximising (SENSE: :MINIMIZE or :MAXIMIZE) the
linear EXPRESSION under CONSTRAINTS, kinds included, as the backend gave it. The variables of the problem solved
are no logic variables, so that acceptance criteria can judge the solution: ?NAME is the symbol NAME of the same
package."))

(defmethod store-optimize ((store linear-store) constraints sense expression &key budget)
  (declare (ignore constraints sense expression budget))
  (error "constraint-logic-protocol: not implemented: ~a" 'store-optimize))

(defun fact-optimum (fact sense expression &key store budget)
  "The optimize-protocol solution of minimising or maximising (SENSE: :MINIMIZE or :MAXIMIZE) the linear
EXPRESSION over FACT's variables: :OPTIMAL, :FEASIBLE with a bound, :INFEASIBLE, :UNBOUNDED or :BUDGET."
  (declare (ignore fact sense expression store budget))
  (error "constraint-logic-protocol: not implemented: ~a" 'fact-optimum))
