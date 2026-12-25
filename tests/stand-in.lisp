(in-package #:constraint-logic-protocol/tests)

;;; Helpers of the protocol's own tests, and the stand-in backend: a CONSTRAINT-LOGIC-BACKEND that evaluates
;;; nothing. Its model is the base facts it was given plus the canned facts it was made with, and it records
;;; every call, so the tests see what the front functions hand to a backend and what they do with its answers.

(defvar *sink* nil "Where a test puts a value it does not need, so that the call cannot be dropped.")

(defun simplex () (make-instance 'optimize-backend-simplex:simplex-backend))

(defun exact-store (&optional budget)
  "A store on a fresh exact simplex backend."
  (make-store :backend (simplex) :budget budget))

(defun fact (pattern &rest constraints)
  (make-constrained-fact pattern constraints))

(defun fact-form (fact)
  "(pattern constraint...) of FACT, or FACT itself when it is not a constrained fact."
  (if (typep fact 'constrained-fact)
      (cons (constrained-fact-pattern fact) (constrained-fact-constraints fact))
      fact))

(defun fact-forms (facts) (mapcar #'fact-form facts))

(defun same-facts-p (facts expected)
  "True when FACTS and EXPECTED, lists of constrained facts, are the same set up to the names of variables."
  (and (= (length facts) (length expected))
       (every (lambda (f) (member f expected :test #'constrained-fact=)) facts)
       (every (lambda (f) (member f facts :test #'constrained-fact=)) expected)))

(defun call-for-syntax-reason (thunk)
  "The reason of the CONSTRAINT-LOGIC-SYNTAX-ERROR THUNK signals, and its form; :NO-ERROR when it returns."
  (handler-case (progn (setf *sink* (funcall thunk)) :no-error)
    (constraint-logic-syntax-error (c)
      (values (constraint-logic-syntax-error-reason c) (constraint-logic-syntax-error-form c)))))

(defmacro syntax-reason (&body body) `(call-for-syntax-reason (lambda () ,@body)))

(defun call-for-unsupported-feature (thunk)
  "The feature of the CONSTRAINT-LOGIC-UNSUPPORTED THUNK signals, and its form; :NO-ERROR when it returns."
  (handler-case (progn (setf *sink* (funcall thunk)) :no-error)
    (constraint-logic-unsupported (c)
      (values (constraint-logic-unsupported-feature c) (constraint-logic-unsupported-form c)))))

(defmacro unsupported-feature (&body body) `(call-for-unsupported-feature (lambda () ,@body)))

(defun call-with-optimize-budget (thunk allowance)
  "The values of THUNK as a list, and how often OPTIMIZE-BUDGET-EXCEEDED was signalled. Each time ALLOWANCE
more steps are stored, or none when ALLOWANCE is NIL."
  (let ((signals 0))
    (values (handler-bind ((op:optimize-budget-exceeded
                             (lambda (c)
                               (incf signals)
                               (when allowance (store-value allowance c)))))
              (multiple-value-list (funcall thunk)))
            signals)))

;;; The stand-in backend

(defclass stand-in-backend (constraint-logic-backend)
  ((extra :initarg :extra :initform '() :reader stand-in-extra
          :documentation "Canned constrained facts, in the model besides the base facts.")
   (complete-p :initarg :complete-p :initform t :reader stand-in-complete-p)
   (steps :initarg :steps :initform 0 :reader stand-in-steps)
   (on-evaluate :initarg :on-evaluate :initform nil :reader stand-in-on-evaluate
                :documentation "A function of no arguments called inside BACKEND-EVALUATE, or NIL.")
   (evaluations :initform '() :accessor stand-in-evaluations
                :documentation "One plist per BACKEND-EVALUATE call, the latest first.")
   (explained :initform '() :accessor stand-in-explained
              :documentation "The facts BACKEND-EXPLAIN was asked about, the latest first.")
   (asked-why-not :initform '() :accessor stand-in-asked-why-not
                  :documentation "One plist per BACKEND-WHY-NOT call, the latest first.")))

(defun stand-in (&rest initargs) (apply #'make-instance 'stand-in-backend initargs))

(defmethod backend-capabilities ((backend stand-in-backend)) (list :stand-in))

(defmethod backend-evaluate ((backend stand-in-backend) rules base-facts store &key budget budgeted)
  (push (list :rules rules :base-facts base-facts :store store :budget budget :budgeted budgeted)
        (stand-in-evaluations backend))
  (when (stand-in-on-evaluate backend) (funcall (stand-in-on-evaluate backend)))
  (values (list :stand-in-model (append base-facts (stand-in-extra backend)))
          (stand-in-complete-p backend)
          (stand-in-steps backend)))

(defmethod backend-facts ((backend stand-in-backend) model &key relation)
  (sort (copy-list (remove-if-not (lambda (f)
                                    (or (null relation) (eq relation (first (constrained-fact-pattern f)))))
                                  (second model)))
        #'constrained-fact<))

(defmethod backend-explain ((backend stand-in-backend) model fact)
  (declare (ignore model))
  (push fact (stand-in-explained backend))
  (make-proof :fact fact))

(defmethod backend-why-not ((backend stand-in-backend) model rules atom store)
  (push (list :model model :rules rules :atom atom :store store) (stand-in-asked-why-not backend))
  (make-why-not :fact atom :reasons (list (make-reason :kind :no-match :index 0))))

(defun evaluations (backend) (length (stand-in-evaluations backend)))
(defun last-evaluation (backend key) (getf (first (stand-in-evaluations backend)) key))

(defun stand-in-program (&rest keys &key (backend (stand-in)) (store (exact-store)) &allow-other-keys)
  "MAKE-PROGRAM on a stand-in backend and an exact store unless KEYS say otherwise."
  (apply #'make-program :backend backend :store store keys))
