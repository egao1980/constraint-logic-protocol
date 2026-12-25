(in-package #:constraint-logic-protocol)

;;; CL1: one write of several facts, and the delta of constrained facts it leaves. The contract is the section
;;; "CL1 contract" of cl-stack/docs/capabilities/constraint-logic.md. The structure is in place; every function
;;; with behaviour is a stub.

(defstruct (delta (:constructor %make-delta (added removed))
                  (:copier nil)
                  (:predicate nil))
  "What one write changed in a model: the constrained facts ADDED and REMOVED, each sorted by
CONSTRAINED-FACT<. Immutable. MAKE-DELTA makes them."
  (added '() :type list :read-only t)
  (removed '() :type list :read-only t))

(setf (documentation 'delta-added 'function)
      "The constrained facts of the new model that no fact of the old model is CONSTRAINED-FACT= to, sorted by
CONSTRAINED-FACT<."
      (documentation 'delta-removed 'function)
      "The constrained facts of the old model that no fact of the new model is CONSTRAINED-FACT= to, sorted by
CONSTRAINED-FACT<.")

(defun not-implemented (name)
  "The stub of NAME. Goes with the last stub."
  (error "constraint-logic-protocol: not implemented: ~(~A~)" name))

(defun make-delta (&key added removed)
  "A delta of the constrained facts ADDED and REMOVED, each sorted by CONSTRAINED-FACT<."
  (declare (ignore added removed))
  (not-implemented 'make-delta))

(defun delta-empty-p (delta)
  "True when DELTA adds and removes nothing."
  (declare (ignore delta))
  (not-implemented 'delta-empty-p))

(defun apply-delta (facts delta)
  "FACTS, a list of constrained facts, without those DELTA removed and with those it added, sorted by
CONSTRAINED-FACT<."
  (declare (ignore facts delta))
  (not-implemented 'apply-delta))

(defun constrained-fact-form (fact)
  "FACT as a form that :FACTS, :ASSERT and :RETRACT read back: its pattern when it has no constraint, else
(:constrained PATTERN constraint...)."
  (declare (ignore fact))
  (not-implemented 'constrained-fact-form))

(defun delta-form (delta)
  "DELTA as a plain list: (:added (form...) :removed (form...)), each form a CONSTRAINED-FACT-FORM."
  (declare (ignore delta))
  (not-implemented 'delta-form))

(defun update (program &key assert retract budget)
  "One write: remove the base facts RETRACT, then add the base facts ASSERT, each a list of fact forms as
:FACTS takes them, and evaluate once. Values: the delta of the model, and PROGRAM-COMPLETE-P."
  (declare (ignore program assert retract budget))
  (not-implemented 'update))

(defun program-delta (program)
  "The delta of the last write of PROGRAM that returned."
  (declare (ignore program))
  (not-implemented 'program-delta))
