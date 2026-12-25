(in-package #:constraint-logic-protocol)

;;; Programs: rules and base facts, evaluated by a backend on every write.

(defvar *constraint-logic-backend* nil
  "The default backend, NIL until a backend system is loaded or the caller binds it.")

(defvar *constraint-logic-budget* 10000
  "The step budget of a write given none: a finite integer. The number is the implementation's.")

(defvar *constraint-logic-size-limit* 1024
  "The size limit of an evaluation: the largest INTEGER-LENGTH a numerator or a denominator of a number in a
derived fact may have (see FACT-SIZE), or NIL for no limit. A step budget bounds the number of facts, not the
size of their numbers, which recursion can square at every step; this bounds the work of one step. It applies
to the facts a backend derives, not to base facts, queries or answers. A backend that derives a larger fact
signals CONSTRAINT-LOGIC-BUDGET-EXCEEDED with the reason :SIZE and the limit in force before it keeps the
fact: (STORE-VALUE n) makes N bits the limit for the rest of that evaluation; not handled, the evaluation
stops as it does for an exceeded step budget. The number is the implementation's.")

(defstruct (program-state (:constructor make-program-state
                                        (rules base-facts model complete-p steps termination budgeted delta))
                          (:copier nil)
                          (:predicate nil))
  "What one write left: the checked RULES, the canonical BASE-FACTS, the MODEL the backend returned with
COMPLETE-P and STEPS, the TERMINATION of the program with its BUDGETED relations, and the DELTA from the model
before the write to MODEL. Immutable."
  (rules nil :read-only t)
  (base-facts nil :read-only t)
  (model nil :read-only t)
  (complete-p nil :read-only t)
  (steps nil :read-only t)
  (termination nil :read-only t)
  (budgeted nil :read-only t)
  (delta nil :read-only t))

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

(setf (documentation 'program-backend 'function)
      "The backend of PROGRAM: the one every write evaluates through."
      (documentation 'program-store 'function)
      "The constraint store of PROGRAM.")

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

(defun call-deciding (store question)
  "For backends, and how the protocol itself asks. Ask QUESTION, a function of one argument, the budget to ask
STORE with (NIL: the store's own), that returns an answer and whether it was decided, as the store's and the
facts' functions do. While the answer is undecided, signal CONSTRAINT-LOGIC-BUDGET-EXCEEDED with the reason
:STORE and the budget of STORE; with an allowance N from STORE-VALUE, a non-negative integer, the same question
is asked again with the budget N. Values: the answer and T; or NIL and NIL, the undecided answer, when nobody
handled the condition. Nothing is guessed."
  (check-type question (or function symbol))
  (let ((budget nil))
    (loop
      (multiple-value-bind (answer decided-p) (funcall question budget)
        (when decided-p
          (return (values answer t))))
      (setf budget (signal-budget-exceeded :store (store-budget store)))
      (unless budget
        (return (values nil nil)))
      (check-type budget (integer 0)))))

(defun ask-canonical-fact (store pattern constraints)
  "The canonical fact of PATTERN under the checked CONSTRAINTS through CALL-DECIDING. Values: the fact, or NIL
when the constraints cannot hold; and whether it was decided."
  (call-deciding store
                 (lambda (budget)
                   (multiple-value-bind (fact status) (canonical-checked-fact pattern constraints store budget)
                     (values fact (not (eq status :budget)))))))

(defun ask-covers-p (store general specific)
  "FACT-COVERS-P through CALL-DECIDING. Values: the answer, and whether it was decided."
  (call-deciding store
                 (lambda (budget)
                   (fact-covers-p general specific :store store :budget budget))))

(defun read-fact (form store &key where (refuse-infeasible t))
  "The canonical base fact of FORM: an atom, (:constrained ATOM constraint...) or a constrained fact, under the
further constraints WHERE. The constraints are checked as those of a rule. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR
(:MALFORMED, with FORM, or with WHERE as given when that is what is malformed; :NON-LINEAR; :INFEASIBLE-FACT),
CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY) and, when the store cannot decide whether the fact can hold
and nobody gives it a new budget, CONSTRAINT-LOGIC-UNDECIDED; with REFUSE-INFEASIBLE NIL a fact that cannot hold
is NIL."
  (flet ((malformed ()
           (error 'constraint-logic-syntax-error :reason :malformed :form form)))
    (multiple-value-bind (pattern constraints)
        (cond ((typep form 'constrained-fact)
               (values (constrained-fact-pattern form) (constrained-fact-constraints form)))
              ((and (consp form) (eq (first form) :constrained))
               (unless (and (proper-list-p form) (rest form)) (malformed))
               (values (second form) (cddr form)))
              (t (values form '())))
      (unless (flat-atom-p pattern)
        (malformed))
      (let ((constraints (append (check-constraints constraints form)
                                 (check-constraints where where))))
        (multiple-value-bind (fact decided-p) (ask-canonical-fact store pattern constraints)
          (cond (fact fact)
                ((not decided-p)
                 ;; The store could not say within its budget whether the fact can hold and nobody allowed
                 ;; more: the fact is neither canonical nor refused, so the write cannot go on.
                 (error 'constraint-logic-undecided :form form :budget (store-budget store)))
                (refuse-infeasible
                 (error 'constraint-logic-syntax-error :reason :infeasible-fact :form form))
                (t nil)))))))

(defun check-program (rules base-facts request)
  "Check the program of the checked RULES and the canonical BASE-FACTS as a whole. Values: its termination,
:STATIC or :BUDGET, and the budgeted relations. Signals CONSTRAINT-LOGIC-UNSUPPORTED (:CONSTRAINT-NEGATION,
:CONSTRAINT-BUILTIN) for a negated atom or a built-in with a variable that can be a constraint variable, with
the literal as it was given; lets LOGIC-PROTOCOL:LOGIC-UNSTRATIFIABLE through; and, when REQUEST is :STATIC and
the program needs a step budget, signals CONSTRAINT-LOGIC-UNBOUNDED-RECURSION with the restart CONTINUE."
  (let ((table (open-position-table rules (mapcar #'constrained-fact-pattern base-facts))))
    (dolist (rule rules)
      (loop for literal in (rule-body rule)
            for given in (rule-given-body rule)
            do (unless (positive-atom-p literal)
                 (when (some (lambda (variable) (constraint-variable-candidate-p variable rule table))
                             (form-variables (rest literal)))
                   (error 'constraint-logic-unsupported
                          :feature (if (negated-literal-p literal) :constraint-negation :constraint-builtin)
                          :form given)))))
    (lp:stratify (mapcar #'rule-logic-rule rules))
    (let ((budgeted (budgeted-relations rules table)))
      (when (and budgeted (eq request :static))
        (cerror "Go on under the step budget." 'constraint-logic-unbounded-recursion :relations budgeted))
      (values (if budgeted :budget :static) budgeted))))

(defun change-base-facts (old retract assert)
  "The base facts OLD without RETRACT and then with ASSERT, all canonical. Values: the new base facts, those
added, each once and in the order given, and those removed. A fact in both lists is not removed."
  (let ((retracted (fact-table retract))
        (asserted (fact-table assert)))
    (flet ((goes-p (fact)
             (and (in-fact-table-p fact retracted)
                  (not (in-fact-table-p fact asserted)))))
      (let* ((kept (remove-if #'goes-p old))
             (added (new-facts assert (fact-table kept))))
        (values (append kept added) added (remove-if-not #'goes-p old))))))

(defun next-state (backend store request before rules base-facts asserted retracted budget)
  "The PROGRAM-STATE of RULES over BASE-FACTS, checked as a whole under the termination REQUEST and then
evaluated: by BACKEND-UPDATE from the state BEFORE when BACKEND is incremental and BEFORE is complete, else from
nothing. BEFORE is NIL for a new program. ASSERTED and RETRACTED are the base facts added and removed. Changes
nothing: the caller installs the state."
  (check-type budget (or null (integer 0)))
  (multiple-value-bind (termination budgeted) (check-program rules base-facts request)
    (let ((budget (or budget *constraint-logic-budget*))
          (incremental-p (and before
                              (program-state-complete-p before)
                              (member :incremental (backend-capabilities backend))))
          ;; read before the backend is called: the difference must not rest on what the backend does to a model
          (facts-before (and before (backend-facts backend (program-state-model before)))))
      (multiple-value-bind (model complete-p steps delta)
          (if incremental-p
              (backend-update backend (program-state-model before) rules base-facts store
                              :asserted asserted :retracted retracted
                              :budget budget :budgeted budgeted)
              (multiple-value-bind (model complete-p steps)
                  (backend-evaluate backend rules base-facts store :budget budget :budgeted budgeted)
                (values model complete-p steps nil)))
        (check-type delta (or null delta))
        (make-program-state rules base-facts model (and complete-p t) steps termination budgeted
                            (or delta (facts-difference facts-before (backend-facts backend model))))))))

(defun unchanged-state (state)
  "STATE after a write that changed no base fact: the same with an empty delta."
  (make-program-state (program-state-rules state) (program-state-base-facts state)
                      (program-state-model state) (program-state-complete-p state)
                      (program-state-steps state) (program-state-termination state)
                      (program-state-budgeted state) (make-delta)))

(defun write-base-facts (program retract assert budget)
  "The one write of a program that exists: remove the canonical facts RETRACT, then add the canonical facts
ASSERT, and evaluate once when that changes the base facts. Returns the new PROGRAM-STATE. Installing it is the
last thing done, so a write that is refused, signals an error or is left leaves PROGRAM as it was."
  (let ((state (program-state program)))
    (multiple-value-bind (base-facts added removed)
        (change-base-facts (program-state-base-facts state) retract assert)
      (setf (program-state program)
            (if (or added removed)
                (next-state (program-backend program) (program-store program)
                            (program-termination-request program) state (program-state-rules state)
                            base-facts added removed budget)
                (unchanged-state state))))))

(defun make-program (&key rules facts backend store budget (termination :budget))
  "A program of RULES and FACTS, checked and evaluated from nothing through the backend. Its PROGRAM-DELTA has
the whole model as added."
  (check-type termination (member :static :budget))
  (let* ((store (or store (default-store)))
         (rules (mapcar #'parse-rule rules))
         (base-facts (new-facts (loop for form in facts collect (read-fact form store))
                                (fact-table '())))
         ;; the backend is resolved after the program was read: a program that is refused reports its own
         ;; defect first
         (backend (resolve-backend backend)))
    (make-instance 'program :backend backend :store store :termination termination
                            :state (next-state backend store termination nil rules base-facts
                                               base-facts '() budget))))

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
  "Add the base fact FACT, an atom, under the constraints WHERE, and evaluate. Returns PROGRAM; the change of the
model is its PROGRAM-DELTA."
  (write-base-facts program '() (list (read-fact fact (program-store program) :where where)) budget)
  program)

(defun retract-fact (program fact &key where budget)
  "Remove the base fact FACT under the constraints WHERE, and evaluate. Returns PROGRAM; the change of the model
is its PROGRAM-DELTA."
  ;; a fact that cannot hold is not a base fact: retracting it changes nothing
  (let ((old (read-fact fact (program-store program) :where where :refuse-infeasible nil)))
    (write-base-facts program (and old (list old)) '() budget)
    program))

(defun agree (pattern fact-pattern fact-variables)
  "Do the atoms PATTERN, of a query, and FACT-PATTERN, of a fact whose variables FACT-VARIABLES are apart from
the query's, agree? Values: a function that replaces the variables of a form under the agreement, and T; or
NIL, NIL. A variable of the fact takes a variable or a number of the query, never another constant: it stands
for a number, and so does the variable of the query it takes, whatever the order of the arguments. A variable
of the query takes the constant the fact has there; of two variables of the query the later takes the earlier."
  (let ((bindings '())
        ;; the variables of the query that a variable of the fact took: each stands for a number from then on
        (numbers '()))
    (labels ((resolve (term)
               (let ((binding (and (lp:logic-variable-p term) (assoc term bindings))))
                 (if binding (resolve (cdr binding)) term)))
             (fact-variable-p (term)
               (and (lp:logic-variable-p term) (member term fact-variables)))
             (number-p (term)
               (or (rationalp term) (fact-variable-p term) (member term numbers)))
             (bind (variable term)
               (push (cons variable term) bindings)
               t)
             (bind-number (variable term)
               ;; VARIABLE stands for a number: TERM is a variable, which stands for one from now on, or a number
               (cond ((lp:logic-variable-p term)
                      (unless (fact-variable-p term) (pushnew term numbers))
                      (bind variable term))
                     ((rationalp term) (bind variable term))
                     (t nil)))
             (unify (mine theirs)
               (let ((mine (resolve mine))
                     (theirs (resolve theirs)))
                 (cond ((equal mine theirs) t)
                       ((fact-variable-p theirs) (bind-number theirs mine))
                       ((fact-variable-p mine) (bind-number mine theirs))
                       ((lp:logic-variable-p mine)
                        (if (number-p mine) (bind-number mine theirs) (bind mine theirs)))
                       ((lp:logic-variable-p theirs)
                        (if (number-p theirs) (bind-number theirs mine) (bind theirs mine)))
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
  "The first fact of PROGRAM's model, in model order, that covers the constrained fact FACT, or NIL; and whether
that is decided. A question the store leaves undecided is signalled with the reason :STORE; not handled, that
fact of the model does not count, and when no other covers FACT the values are NIL, NIL."
  (let ((store (program-store program))
        (all-decided-p t))
    (dolist (candidate (model-facts program (lp:atom-relation (constrained-fact-pattern fact)))
                       (values nil all-decided-p))
      (multiple-value-bind (covers-p decided-p) (ask-covers-p store candidate fact)
        (cond ((not decided-p) (setf all-decided-p nil))
              (covers-p (return (values candidate t))))))))

(defun query (program pattern &key where)
  "The answers to the atom PATTERN under the constraints WHERE: canonical constrained facts over PATTERN's
variables, sorted. Second value: complete-p. A malformed PATTERN is the form of the :MALFORMED error, else a
malformed WHERE as given."
  (unless (flat-atom-p pattern)
    (error 'constraint-logic-syntax-error :reason :malformed :form pattern))
  (let* ((pattern (lp:exact-form pattern))
         (where (check-constraints where where))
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
  "True when a fact of PROGRAM's model covers GROUND-ATOM. Second value, decided-p: T, or NIL when a question
the store left undecided (signalled with the reason :STORE first, and nobody gave a new budget) could change the
answer; the first value is NIL then."
  (multiple-value-bind (covering decided-p)
      (covering-fact program (make-constrained-fact (check-ground-atom ground-atom) '()))
    (values (and covering t) decided-p)))

(defun ask-why-not (program atom)
  "BACKEND-WHY-NOT of the ground ATOM, which no fact of PROGRAM's model covers. Values: the why-not and T; or
NIL and NIL when the backend could not decide it: both its values were NIL. A backend that returns the why-not
alone has decided."
  (multiple-value-bind (answer decided-p)
      (backend-why-not (program-backend program)
                       (program-state-model (program-state program))
                       (program-rules program)
                       atom
                       (program-store program))
    (values answer (and (or answer decided-p) t))))

(defun explain (program fact)
  "The proof of the first fact of the model that covers FACT (a ground atom or a constrained fact); else the
WHY-NOT of a ground atom, or NIL for a constrained fact. Second value, decided-p: T, or NIL when the store left
undecided whether a fact of the model covers FACT (the backend is not asked then) or the backend could not
decide the why-not; the first value is NIL then."
  (let* ((backend (program-backend program))
         (model (program-state-model (program-state program)))
         (atom (unless (typep fact 'constrained-fact) (check-ground-atom fact))))
    (multiple-value-bind (covering decided-p)
        (covering-fact program (if atom (make-constrained-fact atom '()) fact))
      (cond (covering (values (backend-explain backend model covering) t))
            ((not decided-p) (values nil nil))
            (atom (ask-why-not program atom))
            (t (values nil t))))))

(defun why-not (program ground-atom)
  "NIL when GROUND-ATOM holds, else its WHY-NOT. Second value, decided-p: T, or NIL when the store left
undecided whether the atom holds (the backend is not asked then) or the backend could not decide the why-not
(a question of its own to the store stayed undecided and nobody gave a new budget); the first value is NIL
then."
  (let ((atom (check-ground-atom ground-atom)))
    (multiple-value-bind (covering decided-p) (covering-fact program (make-constrained-fact atom '()))
      (cond (covering (values nil t))
            ((not decided-p) (values nil nil))
            (t (ask-why-not program atom))))))
