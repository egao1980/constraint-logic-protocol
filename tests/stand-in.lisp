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

;;; CL1: a stand-in whose models can be scripted, that can list :incremental, and that records BACKEND-UPDATE

(defclass scripted-stand-in (stand-in-backend)
  ((incremental :initarg :incremental :initform nil :reader stand-in-incremental-p
                :documentation "True: the capabilities list :incremental.")
   (complete-p :accessor stand-in-completeness)
   (steps :accessor stand-in-step-count)
   (script :initarg :script :initform '() :accessor stand-in-script
           :documentation "Lists of constrained facts: each evaluation or update that finds one here returns
it as the facts of its model, in place of the base facts and the canned ones.")
   (returned :initform '() :accessor stand-in-returned
             :documentation "The models returned, the latest first.")
   (updates :initform '() :accessor stand-in-updates
            :documentation "One plist per BACKEND-UPDATE call, the latest first.")
   (delta :initarg :delta :initform nil :accessor stand-in-delta
          :documentation "NIL: BACKEND-UPDATE reports no delta. Else a function of the facts of the old and of
the new model that returns the delta it reports.")
   (on-update :initarg :on-update :initform nil :accessor stand-in-on-update
              :documentation "A function of no arguments called inside BACKEND-UPDATE, or NIL.")))

(defun scripted-stand-in (&rest initargs) (apply #'make-instance 'scripted-stand-in initargs))

(defmethod backend-capabilities ((backend scripted-stand-in))
  (if (stand-in-incremental-p backend) (list :stand-in :incremental) (list :stand-in)))

(defun scripted-model (backend base-facts)
  "The model of the next evaluation or update of BACKEND, recorded as returned."
  (let ((model (list :stand-in-model (if (stand-in-script backend)
                                         (pop (stand-in-script backend))
                                         (append base-facts (stand-in-extra backend))))))
    (push model (stand-in-returned backend))
    model))

(defmethod backend-evaluate ((backend scripted-stand-in) rules base-facts store &key budget budgeted)
  (declare (ignore rules store budget budgeted))
  ;; the primary method of the stand-in records the call and runs ON-EVALUATE
  (multiple-value-bind (model complete-p steps) (call-next-method)
    (declare (ignore model))
    (values (scripted-model backend base-facts) complete-p steps)))

(defmethod backend-update ((backend scripted-stand-in) model rules base-facts store
                           &key asserted retracted budget budgeted)
  (push (list :model model :rules rules :base-facts base-facts :store store
              :asserted asserted :retracted retracted :budget budget :budgeted budgeted)
        (stand-in-updates backend))
  (when (stand-in-on-update backend) (funcall (stand-in-on-update backend)))
  (let ((new (scripted-model backend base-facts)))
    (values new
            (stand-in-complete-p backend)
            (stand-in-steps backend)
            (when (stand-in-delta backend)
              (funcall (stand-in-delta backend) (second model) (second new))))))

(defun updates (backend) (length (stand-in-updates backend)))
(defun last-update (backend key) (getf (first (stand-in-updates backend)) key))
