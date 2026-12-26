(in-package #:constraint-logic-protocol)

;;; The constraint store: every question about numbers goes through these generic functions.

(defvar *constraint-store* nil
  "The default store, NIL until bound. See DEFAULT-STORE.")

(defvar *store-budget* 1000
  "The budget of a store made without one: a finite integer. It is optimize-protocol's budget, handed to each
operation the store asks: it counts the rows made by pairing in a projection and the steps of each solve. A
question that runs out is undecided, never guessed. A caller with larger problems raises it, here or with
(MAKE-STORE :BUDGET n).")

(defclass store () ()
  (:documentation "Protocol class of constraint stores."))

(defgeneric store-backend (store)
  (:documentation "The optimize-protocol backend of STORE, or NIL: OPTIMIZE-PROTOCOL:*OPTIMIZE-BACKEND* when asked."))

(defgeneric store-budget (store)
  (:documentation "The budget STORE hands to each optimize-protocol operation."))

(defgeneric store-zero-one-backend (store)
  (:documentation "The optimize-protocol backend STORE asks its 0-1 integer searches, or NIL."))

(defclass linear-store (store)
  ((backend :initarg :backend :initform nil :reader store-backend)
   (zero-one-backend :initarg :zero-one-backend :initform nil :reader store-zero-one-backend)
   (budget :initarg :budget :reader store-budget))
  (:documentation "The store of linear constraints over real, integer and Boolean variables, on an exact
optimize-protocol backend and, for 0-1 searches, a second one when it is given."))

(defun make-store (&key backend budget zero-one-backend)
  "A LINEAR-STORE on BACKEND (NIL: the default optimize backend when asked) with BUDGET (NIL: *STORE-BUDGET*).
ZERO-ONE-BACKEND is a second optimize-protocol backend, such as the bridge of OPTIMIZE-PROTOCOL/SAT. It is asked
the integer searches whose variables are all kept within 0 and 1 by :BOOLEAN or by their own rows, and nothing
else. The answers do not depend on it."
  (check-type budget (or null (integer 0)))
  (make-instance 'linear-store :backend backend :zero-one-backend zero-one-backend
                               :budget (or budget *store-budget*)))

(defun default-store ()
  "*CONSTRAINT-STORE*, or a fresh (MAKE-STORE) when it is NIL."
  (or *constraint-store* (make-store)))

(defgeneric store-satisfiable-p (store constraints &key budget)
  (:documentation "Can CONSTRAINTS hold together, integer variables taking integers? Values: satisfiable-p,
decided-p."))

(defgeneric store-entails-p (store constraints constraint &key budget)
  (:documentation "Does every point of CONSTRAINTS, integer variables taking integers, satisfy CONSTRAINT? Values:
entailed-p, evidence, decided-p. The evidence is that of OPTIMIZE-PROTOCOL:ENTAILS-P over the relaxation, a point
(:NOT-ENTAILED :VALUES point), or NIL for an answer that a search over the integers proved."))

(defgeneric store-project (store constraints variables &key budget)
  (:documentation "CONSTRAINTS projected onto VARIABLES, as a canonical constraint list, the declarations
(:INTEGER v) first. Values: the constraints, and :PROJECTED, :INFEASIBLE or :BUDGET. An integer variable is
eliminated exactly, or CONSTRAINT-LOGIC-UNSUPPORTED is signalled with :INTEGER-ELIMINATION and CONSTRAINTS."))

(defgeneric store-subsumes-p (store general specific &key budget)
  (:documentation "Does every point of the constraints SPECIFIC satisfy every constraint of GENERAL? Values:
subsumes-p, decided-p. A kind GENERAL declares must fall on a constant of the kind or on a variable that SPECIFIC
declares, or makes by an equality, an integer."))

(defgeneric store-bounds (store constraints expression &key budget)
  (:documentation "The least and the greatest value of EXPRESSION under CONSTRAINTS, integer variables taking
integers. Values: lower, upper (NIL for a side that is not bounded), and :BOUNDS; or NIL, NIL and :INFEASIBLE, or
:BUDGET when either side is not proven."))

(defgeneric store-sample (store constraints &key budget)
  (:documentation "One point of CONSTRAINTS. Values: ((variable . value) ...), and :SAMPLE, :INFEASIBLE or :BUDGET."))

(defgeneric store-core (store constraints &key budget)
  (:documentation "The 0-based positions of a subset of CONSTRAINTS that cannot hold, in order, and T; or NIL, NIL
when CONSTRAINTS were not proven empty. No position is that of a kind declaration. The subset is irreducible when
every search ended within the budget; else it may keep a constraint that is not needed. A LINEAR-STORE asks for a
core of constraints that declare no kind without a budget, BUDGET and its own included, as in 0.2.0."))

(defgeneric store-optimize (store constraints sense expression &key budget)
  (:documentation "The optimize-protocol solution of minimising or maximising (SENSE: :MINIMIZE or :MAXIMIZE) the
linear EXPRESSION under CONSTRAINTS, kinds included, as the backend gave it. The variables of the problem solved
are no logic variables, so that acceptance criteria can judge the solution: ?NAME is the symbol NAME of the same
package. The variable ?NIL and an uninterned variable cannot be used, because they have no such name, and ??NAME
becomes ?NAME, which acceptance criteria cannot judge."))

(defgeneric store-solve (store constraints objective &key soft levels budget)
  (:documentation "The optimize-protocol solution of OBJECTIVE, (:minimize e), (:maximize e) or NIL, and the SOFT
constraints, a list of (:constraint id relation :strength strength), under CONSTRAINTS, as the backend gave it.
The violations of LEVELS, strongest first (NIL: :STRONG, :MEDIUM, :WEAK), come before the objective. Variables are
named as STORE-OPTIMIZE names them, and SOFT and LEVELS are not checked here. With an objective and no soft
constraint it is STORE-OPTIMIZE, on every store; a store without a method of its own signals
CONSTRAINT-LOGIC-UNSUPPORTED (:STRENGTHS) with SOFT for the rest. A LINEAR-STORE asks a question with soft
constraints of its exact backend, never of the zero-one one."))

(defun store-options (store budget)
  "The keyword arguments of an optimize-protocol operation asked by STORE: its backend when it has one (else
OPTIMIZE-PROTOCOL:*OPTIMIZE-BACKEND* as it is then) and BUDGET, or the store's own."
  (let ((backend (store-backend store))
        (budget (or budget (store-budget store))))
    (if backend
        (list :backend backend :budget budget)
        (list :budget budget))))

(defun store-search (store system budget &optional objective)
  "The solution of SYSTEM under OBJECTIVE, a point when there is none, integer variables taking integers. The one
place that asks the zero-one backend of STORE."
  (let ((zero-one (and (system-kinded-p system) (store-zero-one-backend store))))
    (if (and zero-one (zero-one-system-p system))
        (op:solve (system-problem system :objective objective :zero-one-p t)
                  :backend zero-one :budget (or budget (store-budget store)))
        (apply #'op:solve (system-problem system :objective objective) (store-options store budget)))))

(defmethod store-satisfiable-p ((store linear-store) constraints &key budget)
  (let ((system (constraint-system constraints)))
    (if (system-refuted-p system)
        (values nil t)
        (ecase (op:solution-status (store-search store system budget))
          ((:optimal :feasible) (values t t))
          (:infeasible (values nil t))
          (:budget (values nil nil))))))

(defun largest-violation (store system violation budget)
  "Search SYSTEM, which has kinds, for the largest value of VIOLATION. :HOLDS when it is proven never positive;
:FAILS and a point where it is; or :UNDECIDED."
  (let* ((solution (store-search store system budget (list :maximize violation)))
         (status (op:solution-status solution)))
    (flet ((point-p (solution) (member (op:solution-status solution) '(:optimal :feasible))))
      (cond ((eq status :infeasible) :holds)
            ((eq status :unbounded)
             ;; there is an integer point with a violation of 1 or more, but the answer names none: ask for it
             (let ((beyond (copy-system system)))
               (setf (system-rows beyond) (append (system-rows system) (list (list '>= violation 1))))
               (let ((solution (store-search store beyond budget)))
                 (if (point-p solution)
                     (values :fails (op:solution-values solution))
                     :undecided))))
            ((and (point-p solution) (plusp (op:solution-objective solution)))
             (values :fails (op:solution-values solution)))
            ;; the bound of a proven optimum is its objective
            ((and (op:solution-bound solution) (<= (op:solution-bound solution) 0)) :holds)
            (t :undecided)))))

(defun system-entails-p (store system problem constraint budget)
  "STORE-ENTAILS-P of the relation CONSTRAINT under SYSTEM, whose SYSTEM-PROBLEM is PROBLEM."
  ;; optimize-protocol answers for the relaxation: what it entails holds at every integer point
  (multiple-value-bind (entailed-p evidence decided-p)
      (apply #'op:entails-p problem constraint (store-options store budget))
    (if (or entailed-p (not (system-kinded-p system)))
        (values entailed-p evidence decided-p)
        (destructuring-bind (relation left right) constraint
          (let ((undecided-p nil))
            (dolist (violation (append (and (member relation '(<= =)) (list (list '- left right)))
                                       (and (member relation '(>= =)) (list (list '- right left))))
                               (if undecided-p (values nil nil nil) (values t nil t)))
              (multiple-value-bind (answer point) (largest-violation store system violation budget)
                (ecase answer
                  (:holds)
                  (:fails (return (values nil (list :not-entailed :values point) t)))
                  (:undecided (setf undecided-p t))))))))))

(defmethod store-entails-p ((store linear-store) constraints constraint &key budget)
  (if (kind-declaration-p constraint)
      (multiple-value-bind (subsumes-p decided-p) (store-subsumes-p store (list constraint) constraints :budget budget)
        (values subsumes-p nil decided-p))
      (let ((system (constraint-system constraints constraint)))
        (if (system-refuted-p system)
            (values t nil t)
            (system-entails-p store system (system-problem system) constraint budget)))))

(defmethod store-subsumes-p ((store linear-store) general specific &key budget)
  (let ((wanted (constraint-system general))
        (system (constraint-system specific general)))
    (cond ((or (system-refuted-p wanted)
               ;; the kinds first: no backend is asked about them
               (notevery (lambda (declaration)
                           (or (constant-kind-p declaration)
                               (member (second declaration) (system-integers system))))
                         (remove-if-not #'kind-declaration-p general)))
           (values nil t))
          ((system-refuted-p system) (values t t))
          (t
           (let ((problem (system-problem system)))
             (dolist (row (relaxed-rows wanted) (values t t))
               (multiple-value-bind (entailed-p evidence decided-p)
                   (system-entails-p store system problem row budget)
                 (declare (ignore evidence))
                 (cond ((not decided-p) (return (values nil nil)))
                       ((not entailed-p) (return (values nil t)))))))))))

(defmethod store-bounds ((store linear-store) constraints expression &key budget)
  (let ((system (constraint-system constraints expression)))
    (flet ((proven-bound (sense)
             (let ((solution (store-search store system budget (list sense expression))))
               (ecase (op:solution-status solution)
                 (:optimal (op:solution-objective solution))
                 (:unbounded nil)
                 (:infeasible (return-from store-bounds (values nil nil :infeasible)))
                 ((:feasible :budget) (return-from store-bounds (values nil nil :budget)))))))
      (cond ((system-refuted-p system)
             (values nil nil :infeasible))
            ((system-kinded-p system)
             (let* ((lower (proven-bound :minimize))
                    (upper (proven-bound :maximize)))
               (values lower upper :bounds)))
            (t
             (apply #'op:implied-bounds (system-problem system) expression (store-options store budget)))))))

(defmethod store-sample ((store linear-store) constraints &key budget)
  (let ((system (constraint-system constraints)))
    (if (system-refuted-p system)
        (values nil :infeasible)
        (let ((solution (store-search store system budget)))
          (ecase (op:solution-status solution)
            ((:optimal :feasible) (values (op:solution-values solution) :sample))
            (:infeasible (values nil :infeasible))
            (:budget (values nil :budget)))))))

(defmethod store-core ((store linear-store) constraints &key budget)
  (let ((system (constraint-system constraints)))
    ;; Only the declared kinds: an equality that makes a variable an integer is a row, and a core that needs the kind
    ;; names that row.
    (setf (system-integers system) (form-variables (remove-if-not #'kind-declaration-p constraints)))
    (if (system-refuted-p system)
        ;; a kind over a constant fails on its own, and a declaration is no member
        (values '() t)
        (multiple-value-bind (rows infeasible-p)
            (apply #'op:infeasible-core (system-problem system)
                   (let ((options (store-options store budget)))
                     ;; Without kinds every search ends, and the core is asked without a budget as before 0.3.0: a
                     ;; why-not needs it also from a store whose budget is too small to prove it.
                     (unless (system-kinded-p system) (remf options :budget))
                     options))
          (values (sort (loop for row in rows collect (nth row (system-positions system))) #'<)
                  (and infeasible-p t))))))

(defun plain-question (constraints objective soft)
  "The question of OBJECTIVE and the checked SOFT constraints under CONSTRAINTS over plain names. Values: the
CONSTRAINT-SYSTEM, the objective, the soft constraints. Constraints refuted on reading have the row (<= 0 -1), so
that the problem says it too."
  (let* ((system (constraint-system constraints objective (mapcar #'third soft)))
         (names (plain-names (system-variables system))))
    (setf (system-rows system) (sublis names (system-rows system))
          (system-variables system) (sublis names (system-variables system))
          (system-integers system) (sublis names (system-integers system))
          (system-booleans system) (sublis names (system-booleans system)))
    (when (system-refuted-p system)
      (push (list '<= 0 -1) (system-rows system)))
    (values system (sublis names objective) (replace-in-soft names soft))))

(defmethod store-optimize ((store linear-store) constraints sense expression &key budget)
  (check-type sense (member :minimize :maximize))
  (multiple-value-bind (system objective) (plain-question constraints (list sense expression) '())
    (if (system-refuted-p system)
        (op:make-solution (system-problem system :objective objective) :infeasible)
        (store-search store system budget objective))))

(defmethod store-solve ((store store) constraints objective &key soft levels budget)
  (declare (ignore levels))
  (if (and objective (null soft))
      (store-optimize store constraints (first objective) (second objective) :budget budget)
      (error 'constraint-logic-unsupported :feature :strengths :form soft)))

(defmethod store-solve ((store linear-store) constraints objective &key soft levels budget)
  (if (and objective (null soft))
      (call-next-method)
      (multiple-value-bind (system objective soft) (plain-question constraints objective soft)
        (let ((problem (system-problem system :objective objective :soft soft :levels levels)))
          ;; not STORE-SEARCH: the stages of soft constraints add real variables, which are not 0-1
          (if (system-refuted-p system)
              (op:make-solution problem :infeasible)
              (apply #'op:solve problem (store-options store budget)))))))
