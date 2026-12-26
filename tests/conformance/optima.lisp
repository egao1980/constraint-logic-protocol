(in-package #:constraint-logic-protocol/conformance)

;;; CL2: optimisation in queries, and strengths. The oracle is brute force and shares nothing with the store or
;;; with an optimize-protocol backend: the ground atoms of a relation are enumerated over a grid of points, each is
;;; given its totals and its objective, and the least is taken. Every program keeps its optima on the grid: integer
;;; variables, or real ones whose rows and soft rows are over integers with coefficients 1 and -1.

;;; The oracle

(defun violation-at (relation bindings)
  "By how much RELATION fails under BINDINGS; 0 when it holds."
  (let ((difference (- (value-at (second relation) bindings) (value-at (third relation) bindings))))
    (ecase (first relation)
      (<= (max 0 difference))
      (>= (max 0 (- difference)))
      (= (abs difference)))))

(defun totals-at (soft levels bindings)
  "The total of each of LEVELS over the soft constraints SOFT: weight times violation, summed."
  (loop for level in levels
        collect (loop for (nil nil relation nil strength) in soft
                      for (name weight) = (if (consp strength) strength (list strength 1))
                      when (eq name level)
                        sum (* weight (violation-at relation bindings)))))

(defun rank-at (pattern objective soft levels atom)
  "What ranks ATOM, an instance of PATTERN: the totals, strongest level first, then the objective, to be minimised."
  (let ((bindings (loop for variable in (rest pattern)
                        for value in (rest atom)
                        when (lp:logic-variable-p variable) collect (cons variable value))))
    (append (and soft (totals-at soft levels bindings))
            (and objective
                 (let ((value (value-at (second objective) bindings)))
                   (list (if (eq (first objective) :maximize) (- value) value)))))))

(defun rank< (a b)
  (loop for x in a
        for y in b
        do (cond ((< x y) (return t))
                 ((> x y) (return nil)))))

(defun instance-bindings (pattern atom)
  "The bindings that make ATOM of PATTERN, and T; or NIL, NIL."
  (let ((bindings '()))
    (if (and (eq (first pattern) (first atom))
             (= (length pattern) (length atom))
             (loop for p in (rest pattern)
                   for a in (rest atom)
                   always (cond ((not (lp:logic-variable-p p)) (equal p a))
                                ((assoc p bindings) (equal a (cdr (assoc p bindings))))
                                (t (push (cons p a) bindings) t))))
        (values bindings t)
        (values nil nil))))

(defun answering-atoms (atoms pattern where)
  "Those of ATOMS, which hold, that answer PATTERN under WHERE."
  (remove-if-not (lambda (atom)
                   (multiple-value-bind (bindings instance-p) (instance-bindings pattern atom)
                     (and instance-p (every (lambda (c) (constraint-true-p c bindings)) where))))
                 atoms))

(defun optima-defects (program atoms pattern objective &key where soft levels (values (half-grid 0 13)))
  "What QUERY-OPTIMA and QUERY-BEST of a complete PROGRAM get wrong against brute force over ATOMS, every ground
atom of the relation on the grid, as (law datum ...) lists; NIL when nothing.
  :answers      the optima are not those of the answers of QUERY, in its order
  :unproven     a status that is not :OPTIMAL, or the relation not complete
  :not-an-atom  the atom of an optimum is no atom of its answer, or does not hold
  :answer-rank  an atom of the answer ranks before that of its optimum
  :value        a solution whose objective is not that of its atom
  :best         the best answer does not have the rank of the best atom
  :tie          an atom as good as the best that no tied optimum has, or a tied optimum that is not as good
  :undecided    an undecided optimum although every answer is proven"
  (let* ((levels-in-force (or levels '(:strong :medium :weak)))
         (asked (append (list :where where) (and soft (list :soft soft :levels levels))))
         (expected (answering-atoms atoms pattern where))
         (defects '()))
    (labels ((rank (atom) (rank-at pattern objective soft levels-in-force atom))
             (defect (&rest defect) (push defect defects))
             (check-value (solution atom)
               (unless (eql (op:solution-objective solution)
                            (and objective
                                 (value-at (second objective) (instance-bindings pattern atom))))
                 (defect :value atom (op:solution-objective solution)))))
      (multiple-value-bind (optima complete-p) (apply #'query-optima program pattern objective asked)
        (unless (eq complete-p t) (defect :unproven :optima))
        (unless (equal (fact-forms (mapcar #'optimum-answer optima))
                       (fact-forms (query program pattern :where where)))
          (defect :answers))
        (dolist (optimum optima)
          (let* ((answer (optimum-answer optimum))
                 (solution (optimum-solution optimum))
                 (atom (optimum-atom optimum))
                 (of-answer (fact-atoms answer values)))
            (cond ((not (eq (op:solution-status solution) :optimal)) (defect :unproven (fact-form answer)))
                  ((not (and (member atom of-answer :test #'equal) (holds-p program atom)))
                   (defect :not-an-atom atom))
                  (t (check-value solution atom)
                     (dolist (other of-answer)
                       (when (rank< (rank other) (rank atom))
                         (defect :answer-rank (fact-form answer) atom other))))))))
      (let* ((best (apply #'query-best program pattern objective asked))
             (solution (best-answer-solution best))
             (ties (best-answer-optima best)))
        (unless (eq (best-answer-complete-p best) t) (defect :unproven :best))
        (when (best-answer-undecided best) (defect :undecided))
        (if (null expected)
            (unless (and (eq (op:solution-status solution) :infeasible) (null ties)) (defect :best nil))
            (let ((least (reduce (lambda (a b) (if (rank< b a) b a)) (mapcar #'rank expected))))
              (cond ((or (not (eq (op:solution-status solution) :optimal)) (null ties)) (defect :best least))
                    (t (check-value solution (optimum-atom (first ties)))
                       (dolist (tie ties)
                         (unless (equal (rank (optimum-atom tie)) least)
                           (defect :tie (optimum-atom tie) least)))
                       (dolist (atom expected)
                         (when (and (equal (rank atom) least)
                                    (notany (lambda (tie)
                                              (member atom (fact-atoms (optimum-answer tie) values) :test #'equal))
                                            ties))
                           (defect :tie atom least)))))))))
    (nreverse defects)))

;;; Panels and slots: real widths

(defparameter *width-rules*
  '((rule (fits ?panel ?slot ?w) :- (min-width ?panel ?lo) (slot-width ?slot ?hi)
     (:where (<= ?lo ?w) (<= ?w ?hi)))
    (rule (beside ?a ?b ?x ?y) :- (fits ?a left ?x) (fits ?b right ?y) (apart ?a ?b) (total ?t)
     (:where (<= (+ ?x ?y) ?t)))))

(defparameter *width-facts*
  '((min-width nav 2) (min-width main 4) (min-width log 7) (slot-width left 6) (slot-width right 9)
    (apart nav main) (apart main nav) (apart nav log) (apart log nav) (total 10)))

(defun width-atoms ()
  "Every ground atom of the two relations on the grid, from the numbers of the facts and not from the program."
  (let* ((least '((nav . 2) (main . 4) (log . 7)))
         (most '((left . 6) (right . 9)))
         (grid (half-grid 0 13))
         (fits (loop for (panel . lo) in least
                     append (loop for (slot . hi) in most
                                  append (loop for w in grid
                                               when (<= lo w hi) collect (list 'fits panel slot w))))))
    (append fits
            (loop for (a b) in '((nav main) (main nav) (nav log) (log nav))
                  append (loop for (nil panel slot x) in fits
                               when (and (eq panel a) (eq slot 'left))
                                 append (loop for (nil other side y) in fits
                                              when (and (eq other b) (eq side 'right) (<= (+ x y) 10))
                                                collect (list 'beside a b x y)))))))

(defun width-program (&rest keys)
  (apply #'program :rules *width-rules* :facts *width-facts* keys))

(deftest-parametrize an-objective-over-real-widths
    ((pattern objective where) :rows '(((fits ?p ?s ?w) (:maximize ?w) ())
                                       ((fits ?p ?s ?w) (:minimize ?w) ())
                                       ((fits main ?s ?w) (:minimize (- 3 (* 2 ?w))) ((<= ?w 5)))
                                       ((fits ?p ?s 5) (:minimize 1) ())
                                       ((fits log left ?w) (:maximize ?w) ())
                                       ((beside ?a ?b ?x ?y) (:maximize (+ ?x ?y)) ())
                                       ((beside ?a ?b ?x ?y) (:maximize (- ?x ?y)) ())
                                       ((beside nav ?b ?x ?y) (:minimize (+ ?x (* 3 ?y))) ((>= ?x 3)))
                                       ((beside ?a ?b ?x ?x) (:maximize ?x) ())))
  (ok (null (optima-defects (width-program) (width-atoms) pattern objective :where where))))

(deftest-parametrize strengths-over-real-widths
    ((pattern objective soft levels)
     :rows '(((fits ?p ?s ?w) nil ((:constraint ideal (= ?w 5) :strength :medium)) nil)
             ((fits ?p ?s ?w) (:maximize ?w) ((:constraint ideal (<= ?w 5) :strength :weak)) nil)
             ;; a level beats any weight below it
             ((fits ?p ?s ?w) nil ((:constraint low (<= ?w 3) :strength :strong)
                                   (:constraint high (>= ?w 9) :strength (:weak 1000)))
              nil)
             ;; inside a level the weights compare
             ((fits ?p ?s ?w) nil ((:constraint low (<= ?w 3) :strength :strong)
                                   (:constraint high (>= ?w 8) :strength (:strong 3)))
              nil)
             ;; no answer can meet it: the answers are ranked by how far they are from it
             ((fits ?p ?s ?w) (:minimize ?w) ((:constraint huge (>= ?w 12) :strength :strong)) nil)
             ((beside ?a ?b ?x ?y) (:maximize ?x) ((:constraint same (= ?x ?y) :strength :high)
                                                   (:constraint wide (>= ?y 6) :strength :low))
              (:high :low))
             ((beside ?a ?b ?x ?y) nil ((:constraint same (= ?x ?y) :strength :low)
                                        (:constraint wide (>= (+ ?x ?y) 9) :strength (:high 1/2))
                                        (:constraint left (>= ?x 4) :strength (:low 2)))
              (:high :low))))
  (ok (null (optima-defects (width-program) (width-atoms) pattern objective :soft soft :levels levels))))

;;; Integer variables, on both stores

(deftest-parametrize an-objective-over-integer-slots
    ((zero-one) :rows '((nil) (t)))
  (let ((program (kind-program *slot-rules* *slot-facts* :zero-one zero-one))
        (atoms (remove-if-not (slot-oracle *slot-facts*)
                              (append (grid-atoms 'slot (numbers 0 12))
                                      (grid-atoms 'pair (numbers 0 12) (numbers 0 12))))))
    (loop for (pattern objective . keys)
            in '(((slot ?t) (:maximize ?t))
                 ((slot ?t) (:minimize ?t) :where ((>= ?t 5/2)))
                 ((slot ?t) nil :soft ((:constraint near (= ?t 7) :strength :weak)))
                 ((pair ?a ?b) (:maximize (- ?a ?b)))
                 ((pair ?a ?b) (:maximize (- (* 2 ?a) ?b)) :where ((>= ?a 2)))
                 ((pair ?a ?b) (:minimize ?b) :soft ((:constraint late (>= ?a 3) :strength :strong)
                                                    (:constraint close (= ?b (+ ?a 3)) :strength :weak))))
          do (ok (null (apply #'optima-defects program atoms pattern objective :values (numbers 0 12) keys))
                 (format nil "~s ~s" pattern objective)))))

(deftest a-soft-question-over-booleans-does-not-depend-on-the-zero-one-backend
  (flet ((asked (zero-one)
           (let ((program (kind-program *choice-rules* *choice-facts* :zero-one zero-one)))
             (list (mapcar #'optimum-form (query-optima program '(cover ?i ?j ?b ?c) '(:minimize (+ ?b (* 2 ?c)))))
                   (best-answer-form
                    (query-best program '(cover ?i ?j ?b ?c) '(:maximize ?c)
                                :soft '((:constraint few (<= (+ ?b ?c) 1) :strength :strong))))))))
    (let ((plain (asked nil)))
      (ok (equal plain (asked t)))
      (ok (eql 1 (getf (second plain) :value)))
      (ok (equal '((cover a b 0 1) (cover b c 0 1))
                 (mapcar (lambda (form) (getf form :atom)) (getf (second plain) :optima)))))))

;;; Generated questions

(defun generated-soft (random variables)
  "One to three soft constraints over VARIABLES with coefficients 1 and -1, over two levels."
  (loop for id in (take random '(one two three) (+ 1 (funcall random 3)))
        collect (list :constraint id
                      (list (pick random '(<= >= =))
                            (if (and (rest variables) (zerop (funcall random 2)))
                                (list (pick random '(+ -)) (first variables) (second variables))
                                (pick random variables))
                            (funcall random 12))
                      :strength (pick random '(:strong :weak (:strong 3) (:weak 1/2))))))

(defun generated-question (random patterns)
  "A pattern, an objective and the keys of a query picked by RANDOM. PATTERNS are (pattern numeric-variable...)."
  (destructuring-bind (pattern &rest variables) (pick random patterns)
    (let ((soft (and (plusp (funcall random 3)) (generated-soft random variables)))
          (objective (list (pick random '(:minimize :maximize))
                           (list* '+ (- (funcall random 5) 2)
                                  (loop for v in variables collect (list '* (- (funcall random 5) 2) v))))))
      (values pattern
              (if (and soft (zerop (funcall random 3))) nil objective)
              (append (and (zerop (funcall random 2))
                           (list :where (list (list (pick random '(<= >=)) (pick random variables) (funcall random 12)))))
                      (and soft (list :soft soft)))))))

(deftest-parametrize generated-questions-over-real-widths
    ((seed) :rows (seeds 1 25))
  (let ((random (make-random (+ 500 seed))))
    (multiple-value-bind (pattern objective keys)
        (generated-question random '(((fits ?p ?s ?w) ?w) ((fits main ?s ?w) ?w) ((beside ?a ?b ?x ?y) ?x ?y)
                                     ((beside ?a nav ?x ?y) ?x ?y)))
      (ok (null (apply #'optima-defects (width-program) (width-atoms) pattern objective keys))
          (format nil "~s ~s ~s" pattern objective keys)))))

(deftest-parametrize generated-questions-over-generated-programs-with-kinds
    ((seed) :rows (seeds 1 25))
  (multiple-value-bind (rules grounded facts grounded-facts) (generated-kind-program seed)
    (let ((program (kind-program rules facts :zero-one (evenp seed)))
          (random (make-random (+ 900 seed)))
          (atoms (remove-if-not (oracle-holds grounded grounded-facts)
                                (append (grid-atoms 'slot (numbers 0 13)) (grid-atoms 'pair (numbers 0 13) (numbers 0 13))
                                        (grid-atoms 'pick (numbers 0 13) '(0 1)) (grid-atoms 'shifted (numbers 0 13))))))
      (dotimes (i 3)
        (multiple-value-bind (pattern objective keys)
            (generated-question random '(((slot ?t) ?t) ((pair ?a ?b) ?a ?b) ((pick ?t ?b) ?t ?b) ((shifted ?u) ?u)))
          (ok (null (apply #'optima-defects program atoms pattern objective :values (numbers 0 13) keys))
              (format nil "~s ~s ~s" pattern objective keys)))))))

;;; Programs that change, and programs that stopped

(deftest an-optimum-is-asked-again-after-a-write
  (let* ((program (width-program))
         (before (query-best program '(fits ?p ?s ?w) '(:maximize ?w)))
         (form (best-answer-form before)))
    (ok (eql 9 (getf form :value)))
    (let ((delta (update program :retract '((slot-width right 9)) :assert '((slot-width right 8)))))
      ;; the delta says that the relation changed, and carries facts only
      (ok (find 'fits (delta-added delta) :key (lambda (f) (first (constrained-fact-pattern f)))))
      (ok (every (lambda (f) (typep f 'constrained-fact)) (append (delta-added delta) (delta-removed delta)))))
    ;; what was handed out is of the program as it was
    (ok (equal form (best-answer-form before)))
    (ok (eql 8 (getf (best-answer-form (query-best program '(fits ?p ?s ?w) '(:maximize ?w))) :value)))
    (ok (equal (best-answer-form (query-best program '(fits ?p ?s ?w) '(:maximize ?w)))
               (best-answer-form
                (query-best (program :rules *width-rules* :facts (program-base-facts program))
                            '(fits ?p ?s ?w) '(:maximize ?w)))))))

(defparameter *climb-rules*
  '((rule (reach ?n) :- (start ?n))
    (rule (reach ?m) :- (reach ?n) (:where (= ?m (+ ?n 1)) (<= ?m 9)))))

(deftest a-stopped-program-has-no-proven-best
  (let* ((stopped (with-budget-handler () (program :rules *climb-rules* :facts '((start 0)) :budget 3)))
         (best (query-best stopped '(reach ?n) '(:maximize ?n)))
         (solution (best-answer-solution best)))
    (ok (null (program-complete-p stopped)))
    (ok (eq :feasible (op:solution-status solution)))
    (ok (null (op:solution-bound solution)))
    (ok (null (best-answer-complete-p best)))
    (ok (null (nth-value 1 (query-optima stopped '(reach ?n) '(:maximize ?n)))))
    ;; each answer that was derived is proven
    (ok (every (lambda (o) (eq :optimal (op:solution-status (optimum-solution o))))
               (query-optima stopped '(reach ?n) '(:maximize ?n))))
    (ok (eql (op:solution-objective solution)
             (reduce #'max (mapcar #'second (patterns stopped 'reach)))))
    (ok (eq :budget (op:solution-status (best-answer-solution (query-best stopped '(reach ?n) '(:minimize ?n)
                                                                          :where '((>= ?n 8))))))))
  (let ((best (query-best (program :rules *climb-rules* :facts '((start 0)) :budget 30) '(reach ?n) '(:maximize ?n))))
    (ok (eq :optimal (op:solution-status (best-answer-solution best))))
    (ok (eql 9 (op:solution-objective (best-answer-solution best))))))

(deftest an-optimum-can-be-explained
  (let* ((program (width-program))
         (best (query-best program '(beside ?a ?b ?x ?y) '(:maximize ?x)))
         (optimum (first (best-answer-optima best)))
         (proof (explain program (optimum-atom optimum))))
    (ok (typep proof 'proof))
    (ok (eq 'beside (first (rule-head (proof-rule proof)))))
    ;; one step further is not in the relation
    (ok (typep (explain program (let ((atom (copy-list (optimum-atom optimum))))
                                  (incf (fourth atom))
                                  atom))
               'why-not))))
