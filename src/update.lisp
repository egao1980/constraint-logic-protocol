(in-package #:constraint-logic-protocol)

;;; UPDATE: one write of several facts. The contract is the section "CL1 contract" of
;;; cl-stack/docs/capabilities/constraint-logic.md.

(defun read-facts (forms store &key (refuse-infeasible t))
  "The canonical facts of FORMS, each read by READ-FACT and the form of its own condition. With REFUSE-INFEASIBLE
NIL a fact that cannot hold is left out. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED, with FORMS) when
FORMS is no proper list."
  (unless (proper-list-p forms)
    (error 'constraint-logic-syntax-error :reason :malformed :form forms))
  (loop for form in forms
        for fact = (read-fact form store :refuse-infeasible refuse-infeasible)
        when fact
          collect fact))

(defun update (program &key assert retract budget)
  "One write: remove the base facts RETRACT, then add the base facts ASSERT, each a list of fact forms as
:FACTS takes them, and evaluate once under the step budget BUDGET. A fact in both lists is a base fact
afterwards. A write that changes no base fact evaluates nothing. A write that is refused, signals an error or is
left by a non-local exit leaves PROGRAM as it was. Values: the delta of the model, and PROGRAM-COMPLETE-P.

Every element is checked as ASSERT-FACT checks its fact, with the element as the form of the condition. A list
that is no proper list (dotted, circular or no list at all) is a CONSTRAINT-LOGIC-SYNTAX-ERROR, :MALFORMED, with
the list as the form. A fact to retract that cannot hold is no error. The conditions and restarts are those of
ASSERT-FACT: CONTINUE on CONSTRAINT-LOGIC-UNBOUNDED-RECURSION under :TERMINATION :STATIC, STORE-VALUE on the
budget signals."
  (let* ((store (program-store program))
         (retracted (read-facts retract store :refuse-infeasible nil))
         (asserted (read-facts assert store))
         (state (write-base-facts program retracted asserted budget)))
    (values (program-state-delta state) (program-state-complete-p state))))

(defun program-delta (program)
  "The delta of the last write of PROGRAM that returned: after MAKE-PROGRAM the whole model as added, after a
write that changed no base fact an empty delta."
  (program-state-delta (program-state program)))
