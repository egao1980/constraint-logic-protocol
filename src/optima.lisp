(in-package #:constraint-logic-protocol)

;;; Optimisation in queries, and strengths (CL2). Stubs of the sealed contract.

(defun not-implemented (name)
  (error "constraint-logic-protocol: not implemented: ~a" name))

(defgeneric store-solve (store constraints objective &key soft levels budget)
  (:documentation "Stub.")
  (:method (store constraints objective &key soft levels budget)
    (declare (ignore store constraints objective soft levels budget))
    (not-implemented 'store-solve)))

(defstruct (optimum (:constructor make-optimum (answer solution)) (:copier nil) (:predicate nil))
  "Stub."
  answer solution)

(defstruct (best-answer (:constructor make-best-answer (solution optima undecided complete-p))
                        (:copier nil) (:predicate nil))
  "Stub."
  solution optima undecided complete-p)

(defun optimum-atom (optimum)
  "Stub."
  (declare (ignore optimum))
  (not-implemented 'optimum-atom))

(defun optimum-form (optimum)
  "Stub."
  (declare (ignore optimum))
  (not-implemented 'optimum-form))

(defun best-answer-form (best)
  "Stub."
  (declare (ignore best))
  (not-implemented 'best-answer-form))

(defun query-optima (program pattern objective &key where soft levels budget)
  "Stub."
  (declare (ignore program pattern objective where soft levels budget))
  (not-implemented 'query-optima))

(defun query-best (program pattern objective &key where soft levels budget)
  "Stub."
  (declare (ignore program pattern objective where soft levels budget))
  (not-implemented 'query-best))
