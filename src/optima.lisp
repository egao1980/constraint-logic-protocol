(in-package #:constraint-logic-protocol)

;;; Optimisation in queries, and strengths (CL2): the optimum of each answer, and of the whole relation. Both ask
;;; STORE-SOLVE and nothing else; what is proven of the relation is read from two ranks of each optimum.

(defstruct (optimum (:constructor make-optimum (answer solution))
                    (:copier nil)
                    (:predicate nil))
  "An answer of a query and the optimize-protocol solution of the question about it."
  (answer nil :read-only t)
  (solution nil :read-only t))

(defstruct (best-answer (:constructor make-best-answer (solution optima undecided complete-p))
                        (:copier nil)
                        (:predicate nil))
  "The optimum over all the answers of a query, and what is proven of it."
  (solution nil :read-only t)
  (optima '() :type list :read-only t)
  (undecided '() :type list :read-only t)
  (complete-p nil :read-only t))

(setf (documentation 'optimum-answer 'function)
      "The answer OPTIMUM is about: a constrained fact, as QUERY gives it."
      (documentation 'optimum-solution 'function)
      "The optimize-protocol solution of the question about the answer, as the backend gave it: :OPTIMAL, :FEASIBLE
(a point, not proven the best), :UNBOUNDED or :BUDGET. Its variables are named without the question mark. For a
ground answer it is made here, :OPTIMAL."
      (documentation 'best-answer-solution 'function)
      "The optimize-protocol solution for the whole relation. Its status, bound and gap are the relation's: :OPTIMAL
and :UNBOUNDED are proven, :FEASIBLE is the best point known (see QUERY-BEST for an unbounded answer with
strengths), :INFEASIBLE says that there is no answer, :BUDGET that no point is known."
      (documentation 'best-answer-optima 'function)
      "The optima that attain the best known, in the order of the query: the ties. NIL for :INFEASIBLE and :BUDGET."
      (documentation 'best-answer-undecided 'function)
      "The optima that are not proven and may hold an atom better than, or as good as, the best known, in the order
of the query. Answers that the query did not give are not among them: see BEST-ANSWER-COMPLETE-P."
      (documentation 'best-answer-complete-p 'function)
      "The second value of QUERY for the question: NIL when an answer may be missing.")

(defun point-known-p (solution)
  "True when SOLUTION has a point. A problem with no variables has one too, and its values are NIL."
  (and (member (op:solution-status solution) '(:optimal :feasible)) t))

(defun optimum-atom (optimum)
  "The ground atom of the answer at the point of the solution, or NIL when the solution has no point. A variable
that the problem does not mention is free, and 0."
  (let ((answer (optimum-answer optimum))
        (solution (optimum-solution optimum)))
    (when (point-known-p solution)
      (sublis (loop for (variable . name) in (plain-names (constrained-fact-variables answer))
                    collect (cons variable (or (cdr (assoc name (op:solution-values solution))) 0)))
              (constrained-fact-pattern answer)))))

(defun solution-form (solution)
  "What both forms say of SOLUTION."
  (list :status (op:solution-status solution) :value (op:solution-objective solution)
        :bound (op:solution-bound solution) :gap (op:solution-gap solution)))

(defun optimum-form (optimum)
  "OPTIMUM as a plain list that reads back: (:answer form :atom atom :status s :value v :bound b :gap g
:violations ((id . amount) ...)), the answer as CONSTRAINED-FACT-FORM gives it, NIL for what there is not. The
violations are those at the point: a solution without one, :UNBOUNDED or :BUDGET, has none to name."
  `(:answer ,(constrained-fact-form (optimum-answer optimum))
    :atom ,(optimum-atom optimum)
            ,@(solution-form (optimum-solution optimum))
    :violations ,(op:solution-violations (optimum-solution optimum))))

(defun best-answer-form (best)
  "BEST as a plain list that reads back: (:status s :value v :bound b :gap g :complete-p c :optima (form ...)
:undecided (form ...)), each optimum as OPTIMUM-FORM gives it, NIL for what there is not."
  `(,@(solution-form (best-answer-solution best))
    :complete-p ,(best-answer-complete-p best)
    :optima ,(mapcar #'optimum-form (best-answer-optima best))
    :undecided ,(mapcar #'optimum-form (best-answer-undecided best))))

;;; The question

(defstruct (question (:constructor make-question (program pattern objective soft levels budget))
                     (:copier nil)
                     (:predicate nil))
  "A checked question about the answers to PATTERN. LEVELS are those in force, none without SOFT constraints."
  program pattern objective soft levels budget)

(defun read-question (program pattern objective soft levels budget)
  "The QUESTION of the arguments of QUERY-OPTIMA, all checked but :WHERE, which QUERY checks before it answers."
  (check-type budget (or null (integer 0)))
  (unless (flat-atom-p pattern)
    (error 'constraint-logic-syntax-error :reason :malformed :form pattern))
  (let* ((pattern (lp:exact-form pattern))
         (variables (form-variables pattern)))
    (check-variable-names variables)
    (multiple-value-bind (soft levels) (check-soft soft levels variables)
      (make-question program pattern (check-objective objective soft variables) soft (and soft levels) budget))))

(defun ask-answer (question answer &key (objective (question-objective question)))
  "The solution of QUESTION, or of its soft constraints under another OBJECTIVE, over ANSWER. NIL when ANSWER has
something else than a number where QUESTION needs one. A ground answer asks no store."
  (let* ((soft (question-soft question))
         (levels (question-levels question))
         (replacements (loop for argument in (lp:atom-args (question-pattern question))
                             for term in (lp:atom-args (constrained-fact-pattern answer))
                             when (lp:logic-variable-p argument)
                               collect (cons argument term)))
         (needed (form-variables (list (question-objective question) (mapcar #'third soft)))))
    (when (loop for (variable . term) in replacements
                always (or (rationalp term) (lp:logic-variable-p term) (not (member variable needed))))
      (let ((objective (sublis replacements objective))
            (soft (replace-in-soft replacements soft)))
        (if (constrained-fact-ground-p answer)
            (op:make-solution (op:make-problem :constraints soft :objective objective :levels levels)
                              :optimal :values '())
            (store-solve (program-store (question-program question)) (constrained-fact-constraints answer)
                         objective :soft soft :levels levels :budget (question-budget question)))))))

(defun question-optima (question where)
  "The optima of the answers to QUESTION under WHERE, in the order of QUERY, and QUERY's second value."
  (multiple-value-bind (answers complete-p)
      (query (question-program question) (question-pattern question) :where where)
    (values (loop for answer in answers
                  for solution = (ask-answer question answer)
                  when solution collect (make-optimum answer solution))
            complete-p)))

(defun query-optima (program pattern objective &key where soft levels budget)
  "The optimum of each answer of (query PROGRAM PATTERN :where WHERE), in the order of QUERY, and QUERY's second
value. OBJECTIVE is (:minimize e) or (:maximize e), e linear over PATTERN's variables, or NIL when there are SOFT
constraints: a list of (:constraint id relation :strength strength), the id a symbol, the strength a level or
(level weight). They remove no answer: the violations of LEVELS, strongest first (NIL: :STRONG, :MEDIUM, :WEAK),
are minimised before the objective. An answer with something else than a number where the objective or a soft
constraint needs one is left out. A ground answer asks no optimize backend. BUDGET, or the store's, is that of
each optimisation; one that it stops is an optimum with the status :FEASIBLE or :BUDGET.
Everything is checked before an answer is computed. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED,
:NON-LINEAR) and CONSTRAINT-LOGIC-UNSUPPORTED: :STRICT-INEQUALITY; :VARIABLE-NAME for a variable of PATTERN that
cannot be named without its question mark (?NIL, ??X, an uninterned one, the second of two that get one name); and
:STRENGTHS when the store has no soft constraints."
  (question-optima (read-question program pattern objective soft levels budget) where))

;;; The whole relation. A rank says how good a point is: the total of each level, strongest first, then the
;;; objective, negated when it is maximised. Less is better, and :UNBOUNDED is less than every number.

(defun rank< (a b)
  (loop for x in a
        for y in b
        unless (eql x y)
          return (or (eq x :unbounded)
                     (and (not (eq y :unbounded)) (< x y)))))

(defun least-rank (ranks)
  "The least of RANKS, or NIL when there is none."
  (when ranks
    (reduce (lambda (a b) (if (rank< b a) b a)) ranks)))

(defun signed (question number)
  "NUMBER, a value of QUESTION's objective, exactly and so that less is better; and back."
  (if (eq :maximize (first (question-objective question)))
      (- (rational number))
      (rational number)))

(defun ideal-rank (question &optional bound)
  "The rank that nothing under BOUND, a proven bound of the objective or NIL, can beat."
  (append (mapcar (constantly 0) (question-levels question))
          (when (question-objective question)
            (list (if bound (signed question bound) :unbounded)))))

(defun violation-totals (question solution)
  "The totals of the levels of QUESTION at the point of SOLUTION."
  (when (question-soft question)
    (mapcar #'rational (op:problem-violation-totals (op:solution-problem solution) (op:solution-values solution)))))

(defun point-rank (question solution)
  (append (violation-totals question solution)
          (when (question-objective question)
            (list (signed question (op:solution-objective solution))))))

(defstruct (standing (:constructor make-standing (optimum point rank limit proven-p))
                     (:copier nil)
                     (:predicate nil))
  "What is known of OPTIMUM: a solution at its best POINT known, of the problem of the optimum, and the RANK of it,
or NIL and NIL; and the LIMIT, a rank that no atom of the answer beats. PROVEN-P when an atom attains the limit,
or atoms come as near to it as one likes, by exact arithmetic."
  optimum point rank limit proven-p)

(defun unbounded-standing (question optimum)
  "The STANDING of OPTIMUM, whose objective has no bound, under soft constraints. Its totals are found by asking the
answer once more without the objective. The point is one of that question: any objective may go with it."
  (let* ((again (ask-answer question (optimum-answer optimum) :objective nil))
         (problem (op:solution-problem (optimum-solution optimum)))
         (point (when (point-known-p again)
                  (op:make-solution problem :feasible
                                    :values (loop for variable in (op:problem-variables problem)
                                                  for name = (op:variable-name variable)
                                                  collect (or (assoc name (op:solution-values again))
                                                              (cons name 0)))
                                    :exact-p (op:solution-exact-p again)
                                    :accuracy (op:solution-accuracy again))))
         (totals (when point (violation-totals question point))))
    (if (and point
             (op:solution-exact-p again)
             (or (eq :optimal (op:solution-status again)) (every #'zerop totals)))
        (let ((rank (append totals '(:unbounded))))
          (make-standing optimum point rank rank t))
        (make-standing optimum point (when point (point-rank question point)) (ideal-rank question) nil))))

(defun optimum-standing (question optimum)
  "The STANDING of OPTIMUM. A solution that is not exact proves nothing, and its bound is not read."
  (let* ((solution (optimum-solution optimum))
         (status (op:solution-status solution))
         (exact-p (op:solution-exact-p solution))
         (ideal (ideal-rank question (and exact-p (op:solution-bound solution)))))
    (cond ((and exact-p (eq status :unbounded))
           (if (question-soft question)
               (unbounded-standing question optimum)
               (make-standing optimum solution ideal ideal t)))
          ((point-known-p solution)
           (let* ((rank (point-rank question solution))
                  (limit (if (and exact-p (eq status :optimal)) rank ideal)))
             (make-standing optimum solution rank limit (and exact-p (equal rank limit)))))
          (t (make-standing optimum nil nil ideal nil)))))

(defun relation-solution (question status standing bound)
  "The solution of the relation: STATUS and BOUND at the point of STANDING, which is NIL when there is no optimum. It
is that of the optimum when STATUS, one that is proven, is its own."
  (if (null standing)
      (multiple-value-bind (system objective soft)
          (plain-question (when (eq status :infeasible) '((<= 0 -1)))
                          (question-objective question) (question-soft question))
        (op:make-solution (system-problem system :objective objective :soft soft :levels (question-levels question))
                          status))
      (let* ((own (optimum-solution (standing-optimum standing)))
             (point (or (standing-point standing) own)))
        (if (and (member status '(:optimal :unbounded)) (eq status (op:solution-status own)))
            own
            ;; MAKE-SOLUTION drops a bound under soft constraints
            (op:make-solution (op:solution-problem own) status
                              :values (op:solution-values point) :bound bound
                              :exact-p (op:solution-exact-p point) :accuracy (op:solution-accuracy point))))))

(defun query-best (program pattern objective &key where soft levels budget)
  "The optimum over all ground atoms that (query PROGRAM PATTERN :where WHERE) answers, a BEST-ANSWER: first the
totals of LEVELS, strongest first, then OBJECTIVE. The arguments, what is left out and what is refused are those of
QUERY-OPTIMA.
The status of BEST-ANSWER-SOLUTION is what is proven of the relation. It is :FEASIBLE, not :OPTIMAL, as long as an
answer whose own optimum is not proven, or one that is missing because the program or the query stopped at a
budget, may hold something better. A solution that is not exact proves nothing. The bound is one of the relation; with
soft constraints there is none.
With soft constraints an answer whose objective has no bound is asked once more, without the objective, for its
totals. When such an answer is the best known and that is not proven, the solution is :FEASIBLE at the point of the
second question: a point of that answer, not its best, since its objective can go on from there."
  (let ((question (read-question program pattern objective soft levels budget)))
    (multiple-value-bind (optima complete-p) (question-optima question where)
      (let* ((standings (loop for optimum in optima collect (optimum-standing question optimum)))
             (best (least-rank (remove nil (mapcar #'standing-rank standings))))
             (ties (when best (remove best standings :key #'standing-rank :test-not #'equal)))
             (proven (find-if #'standing-proven-p ties))
             (limits (mapcar #'standing-limit standings))
             ;; an answer that is missing may be anything
             (limit (least-rank (if complete-p limits (cons (ideal-rank question) limits))))
             (undecided (remove-if (lambda (standing)
                                     (or (standing-proven-p standing)
                                         (and best (rank< best (standing-limit standing)))))
                                   standings))
             (status (cond ((null best) (if (and complete-p (null standings)) :infeasible :budget))
                           ((or (null proven) (rank< limit best)) :feasible)
                           ((eq :unbounded (first (last best))) :unbounded)
                           (t :optimal)))
             (bound (first (last limit))))
        (make-best-answer (relation-solution question status (or proven (first ties) (first standings))
                                             (and (rationalp bound) (signed question bound)))
                          (mapcar #'standing-optimum ties)
                          (mapcar #'standing-optimum undecided)
                          complete-p)))))
