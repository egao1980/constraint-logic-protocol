(in-package #:constraint-logic-protocol)

;;; Programs: rules and base facts, evaluated by a backend on every write.

(defvar *constraint-logic-backend* nil
  "The default backend, NIL until a backend system is loaded or the caller binds it.")

(defvar *constraint-logic-budget* 10000
  "The step budget of a write given none: a finite integer. The number is the implementation's.")

(defstruct (program-state (:constructor make-program-state
                                        (rules base-facts model complete-p steps termination budgeted))
                          (:copier nil)
                          (:predicate nil))
  "What one write left: the checked RULES, the canonical BASE-FACTS, the MODEL the backend returned with
COMPLETE-P and STEPS, and the TERMINATION of the program with its BUDGETED relations. Immutable."
  (rules nil :read-only t)
  (base-facts nil :read-only t)
  (model nil :read-only t)
  (complete-p nil :read-only t)
  (steps nil :read-only t)
  (termination nil :read-only t)
  (budgeted nil :read-only t))

(defclass program ()
  ((backend :initarg :backend :reader program-backend
            :documentation "The backend of the program.")
   (store :initarg :store :reader program-store
          :documentation "The store of the program.")
   (termination :initarg :termination :reader program-termination-request
                :documentation "Internal: :STATIC when every write must need no step budget, else :BUDGET.")
   (state :initarg :state :accessor program-state
          :documentation "Internal: the PROGRAM-STATE of the last write that returned. A write builds a new
one aside and installs it with one assignment."))
  (:documentation "A constraint-logic program. MAKE-PROGRAM makes them."))

(defun default-backend ()
  "*CONSTRAINT-LOGIC-BACKEND*."
  *constraint-logic-backend*)

(defun read-backend ()
  "Ask for a backend on *QUERY-IO*: the arguments of an interactive USE-BACKEND."
  (format *query-io* "~&A constraint-logic backend (a form to evaluate): ")
  (force-output *query-io*)
  (list (eval (read *query-io*))))

(defun resolve-backend (backend)
  "BACKEND, else *CONSTRAINT-LOGIC-BACKEND*, else the error CONSTRAINT-LOGIC-NO-BACKEND with the restart
USE-BACKEND."
  (or backend
      (default-backend)
      (restart-case (error 'constraint-logic-no-backend)
        (use-backend (backend)
          :report "Supply a backend to use."
          :interactive read-backend
          backend))))

(defun ask-store (store question)
  "Ask QUESTION, a function of a budget (NIL: the store's own) that returns an answer and whether it was
decided. While it is undecided, signal CONSTRAINT-LOGIC-BUDGET-EXCEEDED with the reason :STORE and the store's
budget; STORE-VALUE asks again with the allowance given. Values: the answer and T, or NIL and NIL when nobody
handled the condition."
  (let ((budget nil))
    (loop
      (multiple-value-bind (answer decided-p) (funcall question budget)
        (when decided-p
          (return (values answer t))))
      (setf budget (signal-budget-exceeded :store (store-budget store)))
      (unless budget
        (return (values nil nil))))))

(defun ask-canonical-fact (store pattern constraints)
  "CANONICAL-FACT through ASK-STORE. Values: the fact, or NIL when the constraints cannot hold; and whether it
was decided."
  (ask-store store
             (lambda (budget)
               (multiple-value-bind (fact status) (canonical-fact pattern constraints :store store :budget budget)
                 (values fact (not (eq status :budget)))))))

(defun ask-covers-p (store general specific)
  "FACT-COVERS-P through ASK-STORE. Values: the answer, and whether it was decided."
  (ask-store store
             (lambda (budget)
               (fact-covers-p general specific :store store :budget budget))))

(defun read-fact (form store &key where (refuse-infeasible t))
  "The canonical base fact of FORM: an atom, (:constrained ATOM constraint...) or a constrained fact, under the
further constraints WHERE. The constraints are checked as those of a rule. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR
(:MALFORMED, :NON-LINEAR, :INFEASIBLE-FACT) and CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY); with
REFUSE-INFEASIBLE NIL a fact that cannot hold is NIL."
  (flet ((malformed ()
           (error 'constraint-logic-syntax-error :reason :malformed :form form)))
    (multiple-value-bind (pattern constraints)
        (cond ((typep form 'constrained-fact)
               (values (constrained-fact-pattern form) (constrained-fact-constraints form)))
              ((and (consp form) (eq (first form) :constrained))
               (unless (and (proper-list-p form) (rest form)) (malformed))
               (values (second form) (cddr form)))
              (t (values form '())))
      (unless (and (flat-atom-p pattern) (proper-list-p constraints) (proper-list-p where))
        (malformed))
      (let ((constraints (check-constraints (append constraints where) form)))
        (multiple-value-bind (fact decided-p) (ask-canonical-fact store pattern constraints)
          (cond (fact fact)
                ((not decided-p)
                 ;; The store could not say within its budget whether the fact can hold and nobody allowed
                 ;; more: the fact is neither canonical nor refused, so the write cannot go on.
                 (error 'constraint-logic-error))
                (refuse-infeasible
                 (error 'constraint-logic-syntax-error :reason :infeasible-fact :form form))
                (t nil)))))))

(defun check-program (rules base-facts request)
  "Check the program of the checked RULES and the canonical BASE-FACTS as a whole. Values: its termination,
:STATIC or :BUDGET, and the budgeted relations. Signals CONSTRAINT-LOGIC-UNSUPPORTED (:CONSTRAINT-NEGATION,
:CONSTRAINT-BUILTIN) for a negated atom or a built-in with a variable that can be a constraint variable; lets
LOGIC-PROTOCOL:LOGIC-UNSTRATIFIABLE through; and, when REQUEST is :STATIC and the program needs a step budget,
signals CONSTRAINT-LOGIC-UNBOUNDED-RECURSION with the restart CONTINUE."
  (let ((table (open-position-table rules (mapcar #'constrained-fact-pattern base-facts))))
    (dolist (rule rules)
      (dolist (literal (rule-body rule))
        (unless (positive-atom-p literal)
          (when (some (lambda (variable) (constraint-variable-candidate-p variable rule table))
                      (form-variables (rest literal)))
            (error 'constraint-logic-unsupported
                   :feature (if (negated-literal-p literal) :constraint-negation :constraint-builtin)
                   :form literal)))))
    (lp:stratify (mapcar #'rule-ordinary rules))
    (let ((budgeted (budgeted-relations rules table)))
      (when (and budgeted (eq request :static))
        (cerror "Go on under the step budget." 'constraint-logic-unbounded-recursion :relations budgeted))
      (values (if budgeted :budget :static) budgeted))))

(defun evaluate-program (program backend rules base-facts budget)
  "Check the whole program of RULES and BASE-FACTS, evaluate it from nothing through BACKEND and install the
result in PROGRAM. Nothing of PROGRAM changes before the backend has returned, so a write that signals an error
leaves it as it was. Returns PROGRAM."
  (check-type budget (or null (integer 0)))
  (multiple-value-bind (termination budgeted)
      (check-program rules base-facts (program-termination-request program))
    (multiple-value-bind (model complete-p steps)
        (backend-evaluate backend rules base-facts (program-store program)
                          :budget (or budget *constraint-logic-budget*)
                          :budgeted budgeted)
      (setf (program-state program)
            (make-program-state rules base-facts model (and complete-p t) steps termination budgeted))
      program)))

(defun make-program (&key rules facts backend store budget (termination :budget))
  "A program of RULES and FACTS, checked and evaluated from nothing through the backend."
  (check-type termination (member :static :budget))
  (let* ((store (or store (default-store)))
         (rules (mapcar #'parse-rule rules))
         (base-facts (let ((base-facts '()))
                       (dolist (form facts (nreverse base-facts))
                         (pushnew (read-fact form store) base-facts :test #'constrained-fact=))))
         ;; the backend is resolved after the program was read: a program that is refused reports its own
         ;; defect first
         (backend (resolve-backend backend))
         (program (make-instance 'program :backend backend :store store :termination termination)))
    (evaluate-program program backend rules base-facts budget)))

(defun program-rules (program)
  "The rules of PROGRAM, as RULE objects, in order."
  (program-state-rules (program-state program)))

(defun program-base-facts (program)
  "The base facts of PROGRAM, in canonical form."
  (program-state-base-facts (program-state program)))

(defun model-facts (program &optional (relation nil relation-p))
  "The facts of PROGRAM's model, of RELATION when given, in model order: as the backend sorts them."
  (let ((backend (program-backend program))
        (model (program-state-model (program-state program))))
    (if relation-p
        (backend-facts backend model :relation relation)
        (backend-facts backend model))))

(defun program-facts (program &key (relation nil relation-p))
  "The constrained facts of PROGRAM's model (of RELATION when given), sorted by CONSTRAINED-FACT<."
  (if relation-p
      (model-facts program relation)
      (model-facts program)))

(defun program-complete-p (program)
  "NIL when the last evaluation stopped at a budget."
  (program-state-complete-p (program-state program)))

(defun program-steps (program)
  "The steps the last evaluation took."
  (program-state-steps (program-state program)))

(defun program-termination (program)
  ":STATIC or :BUDGET, and the budgeted relations: CHECK-TERMINATION of the program."
  (let ((state (program-state program)))
    (values (program-state-termination state) (program-state-budgeted state))))

(defun assert-fact (program fact &key where budget)
  "Add the base fact FACT, an atom, under the constraints WHERE, and evaluate. Returns PROGRAM."
  (let ((state (program-state program))
        (new (read-fact fact (program-store program) :where where)))
    (if (member new (program-state-base-facts state) :test #'constrained-fact=)
        program
        (evaluate-program program (program-backend program)
                          (program-state-rules state)
                          (append (program-state-base-facts state) (list new))
                          budget))))

(defun retract-fact (program fact &key where budget)
  "Remove the base fact FACT under the constraints WHERE, and evaluate. Returns PROGRAM."
  (let* ((state (program-state program))
         ;; a fact that cannot hold is not a base fact: retracting it changes nothing
         (old (read-fact fact (program-store program) :where where :refuse-infeasible nil)))
    (if (and old (member old (program-state-base-facts state) :test #'constrained-fact=))
        (evaluate-program program (program-backend program)
                          (program-state-rules state)
                          (remove old (program-state-base-facts state) :test #'constrained-fact=)
                          budget)
        program)))

(defun agree (pattern fact-pattern fact-variables)
  "Do the atoms PATTERN, of a query, and FACT-PATTERN, of a fact whose variables FACT-VARIABLES are apart from
the query's, agree? Values: a function that replaces the variables of a form under the agreement, and T; or
NIL, NIL. A variable of the fact takes a variable or a number of the query, never another constant: it stands
for a number. A variable of the query takes the constant the fact has there; of two variables of the query the
later takes the earlier."
  (let ((bindings '()))
    (labels ((resolve (term)
               (let ((binding (and (lp:logic-variable-p term) (assoc term bindings))))
                 (if binding (resolve (cdr binding)) term)))
             (fact-variable-p (term)
               (and (lp:logic-variable-p term) (member term fact-variables)))
             (bind (variable term)
               (push (cons variable term) bindings)
               t)
             (unify (mine theirs)
               (let ((mine (resolve mine))
                     (theirs (resolve theirs)))
                 (cond ((equal mine theirs) t)
                       ((fact-variable-p theirs)
                        (and (or (lp:logic-variable-p mine) (rationalp mine))
                             (bind theirs mine)))
                       ((fact-variable-p mine)
                        (and (or (lp:logic-variable-p theirs) (rationalp theirs))
                             (bind mine theirs)))
                       ((lp:logic-variable-p mine) (bind mine theirs))
                       ((lp:logic-variable-p theirs) (bind theirs mine))
                       (t nil))))
             (replace-variables (form)
               (cond ((consp form) (cons (replace-variables (car form)) (replace-variables (cdr form))))
                     (t (resolve form)))))
      (if (and (equal (lp:atom-relation pattern) (lp:atom-relation fact-pattern))
               (= (length (lp:atom-args pattern)) (length (lp:atom-args fact-pattern)))
               (every #'unify (lp:atom-args pattern) (lp:atom-args fact-pattern)))
          (values #'replace-variables t)
          (values nil nil)))))

(defun check-ground-atom (form)
  "FORM read exactly, when it is a ground atom. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR: :MALFORMED when it is no
atom, :NOT-GROUND when it has a variable."
  (unless (flat-atom-p form)
    (error 'constraint-logic-syntax-error :reason :malformed :form form))
  (let ((atom (lp:exact-form form)))
    (unless (lp:ground-atom-p atom)
      (error 'constraint-logic-syntax-error :reason :not-ground :form form))
    atom))

(defun covering-fact (program fact)
  "The first fact of PROGRAM's model, in model order, that covers the constrained fact FACT; or NIL. A question
the store leaves undecided is signalled with the reason :STORE; not handled, that fact of the model does not
count."
  (let ((store (program-store program)))
    (find-if (lambda (candidate) (values (ask-covers-p store candidate fact)))
             (model-facts program (lp:atom-relation (constrained-fact-pattern fact))))))

(defun query (program pattern &key where)
  "The answers to the atom PATTERN under the constraints WHERE: canonical constrained facts over PATTERN's
variables, sorted. Second value: complete-p."
  (unless (flat-atom-p pattern)
    (error 'constraint-logic-syntax-error :reason :malformed :form pattern))
  (let* ((pattern (lp:exact-form pattern))
         (where (check-constraints where pattern))
         (store (program-store program))
         (taken (form-variables (list pattern where)))
         (complete-p (program-complete-p program))
         (answers '()))
    (dolist (fact (model-facts program (lp:atom-relation pattern)))
      (destructuring-bind (fact-pattern fact-constraints)
          (rename-apart (list (constrained-fact-pattern fact) (constrained-fact-constraints fact)) taken)
        (multiple-value-bind (replace-variables agree-p)
            (agree pattern fact-pattern (form-variables fact-pattern))
          (when agree-p
            (multiple-value-bind (answer decided-p)
                (ask-canonical-fact store
                                    (funcall replace-variables pattern)
                                    (funcall replace-variables (append fact-constraints where)))
              (cond ((not decided-p) (setf complete-p nil))
                    ;; an answer another covers is left out; so are the answers it covers
                    ((null answer))
                    ((some (lambda (kept)
                             (multiple-value-bind (covers-p decided-p) (ask-covers-p store kept answer)
                               (unless decided-p (setf complete-p nil))
                               covers-p))
                           answers))
                    (t (setf answers
                             (cons answer
                                   (remove-if (lambda (kept)
                                                (multiple-value-bind (covers-p decided-p)
                                                    (ask-covers-p store answer kept)
                                                  (unless decided-p (setf complete-p nil))
                                                  covers-p))
                                              answers))))))))))
    (values (sort answers #'constrained-fact<) complete-p)))

(defun holds-p (program ground-atom)
  "True when a fact of PROGRAM's model covers GROUND-ATOM."
  (and (covering-fact program (make-constrained-fact (check-ground-atom ground-atom) '()))
       t))

(defun explain (program fact)
  "The proof of the first fact of the model that covers FACT (a ground atom or a constrained fact); else the
WHY-NOT of a ground atom, or NIL for a constrained fact."
  (let* ((backend (program-backend program))
         (model (program-state-model (program-state program)))
         (atom (unless (typep fact 'constrained-fact) (check-ground-atom fact)))
         (covering (covering-fact program (if atom (make-constrained-fact atom '()) fact))))
    (cond (covering (backend-explain backend model covering))
          (atom (backend-why-not backend model (program-rules program) atom (program-store program)))
          (t nil))))

(defun why-not (program ground-atom)
  "NIL when GROUND-ATOM holds, else its WHY-NOT."
  (let ((atom (check-ground-atom ground-atom)))
    (unless (covering-fact program (make-constrained-fact atom '()))
      (backend-why-not (program-backend program)
                       (program-state-model (program-state program))
                       (program-rules program)
                       atom
                       (program-store program)))))
