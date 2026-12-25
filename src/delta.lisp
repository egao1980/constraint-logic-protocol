(in-package #:constraint-logic-protocol)

;;; Deltas: what a write changed in a model, as data. No program is needed to make, apply or write one.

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

(defmethod print-object ((delta delta) stream)
  (print-unreadable-object (delta stream :type t)
    (format stream "~D added, ~D removed" (length (delta-added delta)) (length (delta-removed delta)))))

(defun sorted-facts (facts)
  "A sorted copy of FACTS."
  (stable-sort (copy-list facts) #'constrained-fact<))

(defun make-delta (&key added removed)
  "A delta of the constrained facts ADDED and REMOVED, each sorted by CONSTRAINED-FACT<. The lists given are
copied, not changed."
  (%make-delta (sorted-facts added) (sorted-facts removed)))

(defun delta-empty-p (delta)
  "True when DELTA adds and removes nothing."
  (and (null (delta-added delta))
       (null (delta-removed delta))))

(defun apply-delta (facts delta)
  "FACTS, a list of constrained facts, without those DELTA removed and with those it added, sorted by
CONSTRAINED-FACT<. An added fact that is there already is not added again. Applied to the facts of a program
before a write, the delta of the write gives the facts after it."
  (let* ((removed (fact-table (delta-removed delta)))
         (kept (remove-if (lambda (fact) (in-fact-table-p fact removed)) facts)))
    (sorted-facts (append kept (new-facts (delta-added delta) (fact-table kept))))))

(defun facts-difference (before after)
  "The delta from the constrained facts BEFORE to the constrained facts AFTER."
  (flet ((without (facts others)
           (let ((table (fact-table others)))
             (remove-if (lambda (fact) (in-fact-table-p fact table)) facts))))
    (make-delta :added (without after before) :removed (without before after))))

(defun constrained-fact-form (fact)
  "FACT as a form that :FACTS, :ASSERT and :RETRACT read back: its pattern when it has no constraint, else
(:constrained PATTERN constraint...). A fresh list. With an integer variable that has no bound the store may leave
the form undecided when it is read back."
  (let ((pattern (copy-tree (constrained-fact-pattern fact)))
        (constraints (copy-tree (constrained-fact-constraints fact))))
    (if constraints
        (list* :constrained pattern constraints)
        pattern)))

(defun delta-form (delta)
  "DELTA as a plain list: (:added (form...) :removed (form...)), each form a CONSTRAINED-FACT-FORM."
  (list :added (mapcar #'constrained-fact-form (delta-added delta))
        :removed (mapcar #'constrained-fact-form (delta-removed delta))))
