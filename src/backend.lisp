(in-package #:constraint-logic-protocol)

;;; The backend side. A backend owns the evaluation; the protocol owns the rest.

(defclass constraint-logic-backend () ()
  (:documentation "Protocol class of constraint-logic backends."))

(defgeneric backend-capabilities (backend)
  (:documentation "A list of keywords."))

(defgeneric backend-evaluate (backend rules base-facts store &key budget budgeted)
  (:documentation "Evaluate the checked RULES over the canonical BASE-FACTS from nothing, asking STORE. BUDGET is
the step budget, BUDGETED the budgeted relations. Values: a model, complete-p, the steps taken."))

(defgeneric backend-facts (backend model &key relation)
  (:documentation "The constrained facts of MODEL (of RELATION when given), sorted by CONSTRAINED-FACT<."))

(defgeneric backend-explain (backend model fact)
  (:documentation "The proof of FACT, a fact of MODEL."))

(defgeneric backend-why-not (backend model rules atom store)
  (:documentation "The WHY-NOT of the ground ATOM, which does not hold in MODEL. Values: the why-not and
decided-p. A backend that had to leave a question to STORE open and got no new budget does not guess: it
returns NIL and NIL. A method that returns the why-not alone has decided."))
