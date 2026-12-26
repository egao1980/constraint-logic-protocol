(in-package #:constraint-logic-protocol/tests)

;;; CL2: optimisation in queries, and strengths. What the protocol decides, on the stand-in backend, whose model is
;;; its base facts. That the optima themselves are right is the conformance suite's, against brute force.

;;; An optimize-protocol backend whose optimisations can be scripted. The questions of the store itself are over
;;; variables with a question mark; an optimisation is over plain names, so it is told apart.

(defclass objective-backend ()
  ((inner :initform (simplex) :reader objective-backend-inner)
   (script :initarg :script :initform '() :accessor objective-backend-script)
   (asked :initform '() :accessor objective-backend-asked))
  (:documentation "An exact simplex backend, but the optimisation of an answer whose variables have the lower bound L
is answered by the entry of L in SCRIPT, a function of the problem and of the simplex backend's solution, when it
has one. ASKED records (problem budget) of each optimisation, the latest first."))

(defun optimisation-p (problem)
  (notany (lambda (v) (lp:logic-variable-p (op:variable-name v))) (op:problem-variables problem)))

(defun lower-end (problem)
  "The right-hand side of the first row (>= x L) of PROBLEM."
  (fourth (find '>= (op:problem-rows problem) :key #'second)))

(defmethod op:backend-capabilities ((backend objective-backend))
  (op:backend-capabilities (objective-backend-inner backend)))

(defmethod op:backend-solve ((backend objective-backend) problem &key budget)
  (let ((solution (op:backend-solve (objective-backend-inner backend) problem :budget budget)))
    (if (optimisation-p problem)
        (let ((entry (cdr (assoc (lower-end problem) (objective-backend-script backend)))))
          (push (list problem budget) (objective-backend-asked backend))
          (if entry (funcall entry problem solution) solution))
        solution)))

(defun stop-at (value &optional bound)
  "The search stopped at the point where the only variable is VALUE."
  (lambda (problem solution)
    (declare (ignore solution))
    (op:make-solution problem :feasible :values (list (cons (op:variable-name (first (op:problem-variables problem)))
                                                            value))
                                        :bound bound)))

(defun stop-with-nothing (&optional bound)
  (lambda (problem solution)
    (declare (ignore solution))
    (op:make-solution problem :budget :bound bound)))

(defun stop-unproven (problem solution)
  "The right point, not proven, without a bound."
  (op:make-solution problem :feasible :values (op:solution-values solution)))

(defun inexact (problem solution)
  (op:make-solution problem (op:solution-status solution) :values (op:solution-values solution) :exact-p nil
                                                          :accuracy 1/1000))

(defparameter *jobs*
  '((:constrained (job a ?t) (>= ?t 0) (<= ?t 10))
    (:constrained (job b ?t) (>= ?t 5) (<= ?t 20))
    (:constrained (job c ?t) (>= ?t 30) (<= ?t 40))))

(defparameter *endless* '(:constrained (job d ?t) (>= ?t 50)))

(defun jobs (&key script (facts *jobs*) (complete-p t) budget)
  "The program of FACTS, on a store whose optimisations are scripted, and the scripted backend."
  (let ((backend (make-instance 'objective-backend :script script)))
    (values (stand-in-program :facts facts :backend (stand-in :complete-p complete-p)
                              :store (make-store :backend backend :budget budget))
            backend)))

(defun names (optima)
  "The second place of the answer of each optimum: which job it is."
  (mapcar (lambda (o) (second (constrained-fact-pattern (optimum-answer o)))) optima))

(defun status-of (solution)
  (list (op:solution-status solution) (op:solution-objective solution) (op:solution-bound solution)))

(defun summary (best)
  "(status objective bound), the names of the tied and of the undecided optima."
  (list (status-of (best-answer-solution best)) (names (best-answer-optima best)) (names (best-answer-undecided best))))

;;; Of each answer

(deftest an-optimum-for-each-answer-in-the-order-of-the-query
  (let ((program (jobs)))
    (multiple-value-bind (optima complete-p) (query-optima program '(job ?j ?t) '(:maximize (+ (* 2 ?t) 1)))
      (ok (eq t complete-p))
      (ok (every (lambda (o) (typep o 'optimum)) optima))
      (ok (equal (fact-forms (query program '(job ?j ?t))) (fact-forms (mapcar #'optimum-answer optima))))
      (ok (equal '((:optimal 21 21) (:optimal 41 41) (:optimal 81 81))
                 (mapcar (lambda (o) (status-of (optimum-solution o))) optima)))
      (ok (equal '((job a 10) (job b 20) (job c 40)) (mapcar #'optimum-atom optima)))
      ;; it is the optimum over the fact
      (ok (equal (mapcar (lambda (o) (status-of (optimum-solution o))) optima)
                 (mapcar (lambda (f) (status-of (fact-optimum f :maximize '(+ (* 2 ?t) 1) :store (exact-store))))
                         (query program '(job ?j ?t))))))
    ;; :where narrows the answers, as in a query
    (ok (equal '((job b 12) (job c 30))
               (mapcar #'optimum-atom (query-optima program '(job ?j ?t) '(:minimize ?t) :where '((>= ?t 12))))))
    (multiple-value-bind (optima complete-p) (query-optima program '(job z ?t) '(:minimize ?t))
      (ok (null optima))
      (ok (eq t complete-p)))))

;;; The point of an optimum is an atom of the answer

(deftest-parametrize the-atom-of-an-optimum
    ((fact objective expected)
     :rows '(;; a number in the answer is a number in the problem
             ((:constrained (p ?x ?y) (= ?x 2) (>= ?y 1) (<= ?y 3)) (:maximize (+ (* 10 ?a) ?b)) (p 2 3))
             ;; two variables that are equal are one
             ((:constrained (p ?x ?y) (= ?x ?y) (>= ?x 1) (<= ?x 3)) (:maximize (+ ?a ?b)) (p 3 3))
             ;; one that nothing mentions is free: 0
             ((:constrained (p ?x ?y) (>= ?x 1)) (:minimize ?a) (p 1 0))
             ((:constrained (p ?x foo) (>= ?x 1)) (:minimize ?a) (p 1 foo))
             ((p 4 5) (:minimize (- ?a ?b)) (p 4 5))
             ((:constrained (p ?x ?y) (:integer ?x) (>= (* 2 ?x) 1) (<= ?y ?x) (<= ?x 4) (>= ?y 0))
              (:maximize (- ?y ?b)) :refused)
             ((:constrained (p ?x ?y) (:integer ?x) (>= (* 2 ?x) 1) (<= ?y ?x) (<= ?x 4) (>= ?y 1/2))
              (:minimize (+ ?a ?b)) (p 1 1/2))))
  (let ((program (stand-in-program :facts (list fact))))
    (if (eq expected :refused)
        (ok (refused :non-linear '(- ?y ?b) (query-optima program '(p ?a ?b) objective)))
        (let ((atom (optimum-atom (first (query-optima program '(p ?a ?b) objective)))))
          (ok (equal expected atom))
          (ok (holds-p program atom))))))

(deftest an-optimum-with-no-point-has-no-atom
  (let ((program (jobs :facts (list *endless* (first *jobs*)) :script (list (cons 0 (stop-with-nothing 3))))))
    (destructuring-bind (a d) (query-optima program '(job ?j ?t) '(:maximize ?t))
      (ok (equal '(:budget nil 3) (status-of (optimum-solution a))))
      (ok (equal '(:unbounded nil nil) (status-of (optimum-solution d))))
      (ok (null (optimum-atom a)))
      (ok (null (optimum-atom d))))))

;;; What is refused, before anything is asked

(defun refused-everywhere-p (kind form pattern objective &rest keys)
  "Both functions refuse the question with KIND carrying FORM, on a program with answers and on one with none, and
no optimisation was asked."
  (loop for facts in (list *jobs* '())
        always (multiple-value-bind (program backend) (jobs :facts facts)
                 (and (refused kind form (apply #'query-optima program pattern objective keys))
                      (refused kind form (apply #'query-best program pattern objective keys))
                      (null (objective-backend-asked backend))))))

(deftest-parametrize an-objective-that-is-refused
    ((kind objective form)
     :rows '((:malformed nil nil)
             (:malformed (:minimize) (:minimize))
             (:malformed (:minimize ?t ?t) (:minimize ?t ?t))
             (:malformed (:maximize . ?t) (:maximize . ?t))
             (:malformed (:least ?t) (:least ?t))
             (:malformed ?t ?t)
             (:malformed (:lex (:minimize ?t)) (:lex (:minimize ?t)))
             (:non-linear (:minimize (* ?t ?t)) (* ?t ?t))
             (:non-linear (:minimize ?u) ?u)
             (:non-linear (:minimize (+ ?t foo)) (+ ?t foo))
             (:malformed (:minimize (+ ?t . 1)) (+ ?t . 1))))
  (ok (refused-everywhere-p kind form '(job ?j ?t) objective)))

(deftest-parametrize a-soft-constraint-that-is-refused
    ((kind element form)
     :rows '((:malformed (<= ?t 3) nil)
             (:malformed (:constraint x (<= ?t 3)) nil)
             (:malformed (:constraint x (<= ?t 3) :strength) nil)
             (:malformed (:constraint x (<= ?t 3) :strength :strong :more 1) nil)
             (:malformed (:constraint x (<= ?t 3) :weight :strong) nil)
             (:malformed (:constraint x (<= ?t 3) :strength :required) nil)
             (:malformed (:constraint x (<= ?t 3) :strength :huge) nil)
             (:malformed (:constraint x (<= ?t 3) :strength nil) nil)
             (:malformed (:constraint x (<= ?t 3) :strength (:strong 0)) nil)
             (:malformed (:constraint x (<= ?t 3) :strength (:strong -1)) nil)
             (:malformed (:constraint x (<= ?t 3) :strength (:strong ?t)) nil)
             (:malformed (:constraint x (<= ?t 3) :strength (:strong 1 2)) nil)
             (:malformed (:constraint nil (<= ?t 3) :strength :strong) nil)
             (:malformed (:constraint 0 (<= ?t 3) :strength :strong) nil)
             (:malformed (:constraint ?x (<= ?t 3) :strength :strong) nil)
             (:malformed (:constraint good (<= ?t 3) :strength :strong) nil)
             (:malformed (:constraint x (<= ?t) :strength :strong) nil)
             (:malformed (:constraint x (:integer ?t) :strength :strong) nil)
             (:malformed (:constraint x (<= ?t (+ 1 . 2)) :strength :strong) nil)
             (:strict-inequality (:constraint x (< ?t 3) :strength :strong) (< ?t 3))
             (:non-linear (:constraint x (<= (* ?t ?t) 3) :strength :strong) (<= (* ?t ?t) 3))
             (:non-linear (:constraint x (<= ?u 3) :strength :strong) (<= ?u 3))
             (:non-linear (:constraint x (<= ?t foo) :strength :strong) (<= ?t foo))))
  ;; beside one that is right, whose id is GOOD; :malformed carries the element
  (let ((soft (list '(:constraint good (>= ?t 1) :strength :weak) element)))
    (ok (refused-everywhere-p kind (or form element) '(job ?j ?t) '(:minimize ?t) :soft soft))
    (ok (refused-everywhere-p kind (or form element) '(job ?j ?t) nil :soft soft))))

(deftest the-lists-of-a-soft-question-that-are-refused
  (let ((dotted '((:constraint x (<= ?t 3) :strength :strong) . 3))
        (good '((:constraint x (<= ?t 3) :strength :high))))
    (ok (refused-everywhere-p :malformed dotted '(job ?j ?t) '(:minimize ?t) :soft dotted))
    (dolist (levels '((:high :high) (:high nil) (:required :high) (:high 1) (:high . :low) :high))
      (ok (refused-everywhere-p :malformed levels '(job ?j ?t) '(:minimize ?t) :soft good :levels levels)))
    ;; :high is no level unless the question says so
    (ok (refused-everywhere-p :malformed (first good) '(job ?j ?t) '(:minimize ?t) :soft good))
    (ok (query-best (jobs) '(job ?j ?t) '(:minimize ?t) :soft good :levels '(:high)))))

(deftest a-variable-with-no-name-in-a-problem-is-refused
  (dolist (variable (list '?nil '??t (make-symbol "?t")))
    (let ((program (jobs)))
      (dolist (ask (list #'query-optima #'query-best))
        (multiple-value-bind (feature form)
            (unsupported-feature (funcall ask program (list 'job '?j variable) (list :minimize variable)))
          (ok (eq :variable-name feature))
          (ok (eq variable form)))
        ;; also when the objective does not mention it
        (ok (eq :variable-name
                (unsupported-feature (funcall ask program (list 'job variable '?t) '(:minimize ?t)))))))))

(deftest the-pattern-and-the-where-are-checked-as-in-a-query
  (dolist (ask (list #'query-optima #'query-best))
    (ok (refused :malformed 'job (funcall ask (jobs) 'job '(:minimize 1))))
    (ok (refused :malformed '((<= ?t)) (funcall ask (jobs) '(job ?j ?t) '(:minimize ?t) :where '((<= ?t)))))
    (ok (refused :strict-inequality '(< ?t 3) (funcall ask (jobs) '(job ?j ?t) '(:minimize ?t) :where '((< ?t 3)))))))

;;; Ground answers, and answers that are not numbers

(deftest a-ground-answer-asks-no-backend
  (let* ((op:*optimize-backend* nil)
         (program (make-program :facts '((cost a 5) (cost b 3) (cost c 3)) :backend (stand-in)
                                :store (make-store)))
         (optima (query-optima program '(cost ?x ?c) '(:minimize (* 2 ?c))))
         (best (query-best program '(cost ?x ?c) '(:minimize (* 2 ?c)))))
    (ok (equal '((:optimal 10 10) (:optimal 6 6) (:optimal 6 6))
               (mapcar (lambda (o) (status-of (optimum-solution o))) optima)))
    (ok (equal '((:optimal 6 6) (b c) ()) (summary best)))
    (ok (equal '(cost b 3) (optimum-atom (first (best-answer-optima best)))))
    (ok (equal '(((near . 2)) () ())
               (mapcar (lambda (o) (op:solution-violations (optimum-solution o)))
                       (query-optima program '(cost ?x ?c) nil
                                     :soft '((:constraint near (<= ?c 3) :strength (:strong 7)))))))
    (ok (equal '(b c) (names (best-answer-optima
                              (query-best program '(cost ?x ?c) nil
                                          :soft '((:constraint near (<= ?c 3) :strength (:strong 7))))))))
    ;; an infeasible relation and an unknown one need none either
    (ok (equal '((:infeasible nil nil) () ()) (summary (query-best program '(price ?x ?c) '(:minimize ?c)))))))

(deftest an-answer-that-is-not-a-number-under-the-objective-is-left-out
  (let ((program (stand-in-program :facts '((size a 5) (size b large) (size c "9") (size d 7)))))
    (ok (equal '(a d) (names (query-optima program '(size ?x ?n) '(:maximize ?n)))))
    (ok (equal '((:optimal 7 7) (d) ()) (summary (query-best program '(size ?x ?n) '(:maximize ?n)))))
    (ok (equal '(a d) (names (query-optima program '(size ?x ?n) nil
                                           :soft '((:constraint small (<= ?n 1) :strength :weak))))))
    ;; a variable the question does not mention may be anything
    (ok (= 4 (length (query-optima program '(size ?x ?n) '(:maximize 1)))))
    (ok (null (query-optima program '(size ?x ?n) '(:maximize ?x))))
    (ok (equal '((:infeasible nil nil) () ()) (summary (query-best program '(size ?x ?n) '(:maximize ?x)))))))

;;; A search that ends early

(deftest the-solution-of-an-answer-is-the-one-the-backend-gave
  (let* ((given '())
         (script (list (cons 5 (lambda (problem solution)
                                 (declare (ignore solution))
                                 (first (push (op:make-solution problem :feasible :values '((t . 9)) :bound 5) given))))))
         (optimum (second (query-optima (jobs :script script) '(job ?j ?t) '(:minimize ?t)))))
    (ok (eq (first given) (optimum-solution optimum)))
    (ok (= 4 (op:solution-gap (optimum-solution optimum))))
    (ok (equal '(job b 9) (optimum-atom optimum)))))

(deftest the-budget-of-a-question-is-that-of-each-search
  (multiple-value-bind (program backend) (jobs :budget 77)
    (flet ((budgets () (mapcar #'second (objective-backend-asked backend))))
      (query-optima program '(job ?j ?t) '(:minimize ?t))
      (ok (equal '(77 77 77) (budgets)))
      (setf (objective-backend-asked backend) '())
      (query-best program '(job ?j ?t) '(:minimize ?t) :budget 50)
      (ok (equal '(50 50 50) (budgets)))
      (ok (signals (setf *sink* (query-optima program '(job ?j ?t) '(:minimize ?t) :budget -1)) 'type-error)))))

(deftest a-search-that-ends-early-is-an-answer-and-no-store-signal
  (let ((signals 0))
    (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (declare (ignore c)) (incf signals))))
      (let ((program (jobs :script (list (cons 0 (stop-with-nothing)) (cons 5 (stop-at 9 5))))))
        (ok (equal '((:budget nil nil) (:feasible 9 5) (:optimal 30 30))
                   (mapcar (lambda (o) (status-of (optimum-solution o)))
                           (query-optima program '(job ?j ?t) '(:minimize ?t)))))
        (ok (eq t (nth-value 1 (query-optima program '(job ?j ?t) '(:minimize ?t)))))))
    (ok (zerop signals))))

;;; Of the whole relation

(deftest-parametrize the-best-of-a-relation
    ((objective script expected)
     :rows (list
            (list '(:minimize ?t) '() '((:optimal 0 0) (a) ()))
            (list '(:maximize ?t) '() '((:optimal 40 40) (c) ()))
            ;; a constant objective: every answer is as good
            (list '(:minimize 3) '() '((:optimal 3 3) (a b c) ()))
            ;; the best known is not proven; the bound is that of the relation
            (list '(:minimize ?t) (list (cons 0 (stop-at 3 0))) '((:feasible 3 0) (a) (a)))
            (list '(:minimize ?t) (list (cons 0 (stop-at 3))) '((:feasible 3 nil) (a) (a)))
            ;; another answer is better than the point of the stopped one, which might still be better
            (list '(:minimize ?t) (list (cons 0 (stop-at 8 1))) '((:feasible 5 1) (b) (a)))
            (list '(:minimize ?t) (list (cons 0 (stop-with-nothing 2))) '((:feasible 5 2) (b) (a)))
            (list '(:minimize ?t) (list (cons 0 (stop-with-nothing))) '((:feasible 5 nil) (b) (a)))
            ;; its bound says that it is not better, but it may be as good
            (list '(:minimize ?t) (list (cons 0 (stop-with-nothing 5))) '((:optimal 5 5) (b) (a)))
            (list '(:minimize ?t) (list (cons 0 (stop-at 8 5))) '((:optimal 5 5) (b) (a)))
            ;; a point as good as its bound is proven
            (list '(:minimize ?t) (list (cons 0 (stop-at 5 5))) '((:optimal 5 5) (a b) ()))
            ;; an unproven answer that cannot compete
            (list '(:minimize ?t) (list (cons 5 (stop-with-nothing 5))) '((:optimal 0 0) (a) ()))
            (list '(:minimize ?t) (list (cons 30 (stop-at 35 30))) '((:optimal 0 0) (a) ()))
            (list '(:minimize ?t) (list (cons 30 (stop-at 35))) '((:feasible 0 nil) (a) (c)))
            ;; upwards
            (list '(:maximize ?t) (list (cons 30 (stop-at 33 40))) '((:feasible 33 40) (c) (c)))
            (list '(:maximize ?t) (list (cons 30 (stop-at 12 40))) '((:feasible 20 40) (b) (c)))
            (list '(:maximize ?t) (list (cons 5 (stop-with-nothing 40))) '((:optimal 40 40) (c) (b)))
            ;; nothing is known
            (list '(:minimize ?t) (list (cons 0 (stop-with-nothing 1)) (cons 5 (stop-with-nothing 5))
                                        (cons 30 (stop-with-nothing 29)))
                  '((:budget nil 1) () (a b c)))
            (list '(:minimize ?t) (list (cons 0 (stop-with-nothing 1)) (cons 5 (stop-with-nothing))
                                        (cons 30 (stop-with-nothing 29)))
                  '((:budget nil nil) () (a b c)))
            ;; what is not exact proves nothing, whatever it says
            (list '(:minimize ?t) (list (cons 0 #'inexact)) '((:feasible 0 nil) (a) (a)))
            (list '(:minimize ?t) (list (cons 30 #'inexact)) '((:feasible 0 nil) (a) (c)))))
  (let* ((program (jobs :script script))
         (best (query-best program '(job ?j ?t) objective)))
    (ok (typep best 'best-answer))
    (ok (eq t (best-answer-complete-p best)))
    (ok (equal expected (summary best)))))

(deftest-parametrize the-best-of-an-incomplete-relation
    ((facts objective expected)
     :rows (list (list *jobs* '(:minimize ?t) '((:feasible 0 nil) (a) ()))
                 (list '() '(:minimize ?t) '((:budget nil nil) () ()))
                 ;; nothing is better than no bound
                 (list (cons *endless* *jobs*) '(:maximize ?t) '((:unbounded nil nil) (d) ()))
                 (list (cons *endless* *jobs*) '(:minimize ?t) '((:feasible 0 nil) (a) ()))))
  (let ((best (query-best (jobs :facts facts :complete-p nil) '(job ?j ?t) objective)))
    (ok (null (best-answer-complete-p best)))
    (ok (equal expected (summary best)))))

(deftest an-unbounded-relation
  (let ((facts (cons *endless* *jobs*)))
    (ok (equal '((:unbounded nil nil) (d) ()) (summary (query-best (jobs :facts facts) '(job ?j ?t) '(:maximize ?t)))))
    ;; an answer with no bound known may be unbounded too; one with a bound is not
    (ok (equal '((:unbounded nil nil) (d) (a))
               (summary (query-best (jobs :facts facts :script (list (cons 0 (stop-with-nothing))
                                                                     (cons 5 (stop-with-nothing 20))))
                                    '(job ?j ?t) '(:maximize ?t)))))))

(deftest an-answer-the-query-leaves-undecided
  (let* ((store (make-counting-store))
         (program (stand-in-program :facts (cons '(job g 7) *jobs*) :store store)))
    ;; from now on the store decides nothing, and nobody answers its signal: only the ground answer is left
    (setf (counting-store-budget store) 0)
    (ok (null (nth-value 1 (query program '(job ?j ?t)))))
    (multiple-value-bind (optima complete-p) (query-optima program '(job ?j ?t) '(:minimize ?t))
      (ok (equal '(g) (names optima)))
      (ok (null complete-p)))
    (let ((best (query-best program '(job ?j ?t) '(:minimize ?t))))
      (ok (null (best-answer-complete-p best)))
      (ok (equal '((:feasible 7 nil) (g) ()) (summary best))))
    (ok (equal '((:budget nil nil) () ()) (summary (query-best program '(job a ?t) '(:minimize ?t)))))))

;;; The solution of the relation says what is proven of the relation

(deftest a-proven-best-is-the-solution-of-its-answer
  (let ((best (query-best (jobs) '(job ?j ?t) '(:minimize ?t))))
    (ok (eq (best-answer-solution best) (optimum-solution (first (best-answer-optima best)))))))

(deftest the-optimum-of-one-answer-is-not-handed-out-as-that-of-the-relation
  (let* ((best (query-best (jobs :script (list (cons 0 (stop-with-nothing 2)))) '(job ?j ?t) '(:minimize ?t)))
         (solution (best-answer-solution best))
         (own (optimum-solution (first (best-answer-optima best)))))
    (ok (eq :optimal (op:solution-status own)))
    (ok (eq :feasible (op:solution-status solution)))
    (ok (eq (op:solution-problem own) (op:solution-problem solution)))
    (ok (equal (op:solution-values own) (op:solution-values solution)))
    (ok (= 3 (op:solution-gap solution)))
    ;; so acceptance criteria judge the relation: its gap, and that it is not proven
    (ok (accepted-p solution :facts '((:at-most :gap 0 3))))
    (ok (not (accepted-p solution :facts '((:at-most :gap 0 2)))))
    (ok (not (accepted-p solution :criteria (optimize-protocol/acceptance:make-criteria :goal '(:status :optimal)))))
    (ok (accepted-p own :criteria (optimize-protocol/acceptance:make-criteria :goal '(:status :optimal))))))

(deftest the-bound-of-a-stopped-answer-is-not-that-of-the-relation
  (flet ((best (complete-p &rest script)
           (query-best (jobs :script script :complete-p complete-p) '(job ?j ?t) '(:minimize ?t))))
    ;; the best known has the bound 2 and the other one 1
    (ok (equal '((:feasible 3 1) (a) (a b)) (summary (best t (cons 0 (stop-at 3 2)) (cons 5 (stop-with-nothing 1))))))
    (ok (equal '((:feasible 3 nil) (a) (a b)) (summary (best t (cons 0 (stop-at 3 2)) (cons 5 (stop-with-nothing))))))
    ;; what was not derived has no bound
    (ok (equal '((:feasible 3 nil) (a) (a)) (summary (best nil (cons 0 (stop-at 3 2))))))
    (ok (equal '((:budget nil nil) () (a b c))
               (summary (best nil (cons 0 (stop-with-nothing 1)) (cons 5 (stop-with-nothing 2))
                              (cons 30 (stop-with-nothing 3))))))))

(deftest there-is-always-a-solution-to-judge
  (dolist (best (list (query-best (jobs :facts '()) '(job ?j ?t) '(:minimize ?t))
                      (query-best (jobs :facts '()) '(job ?j ?t) nil
                                  :soft '((:constraint x (<= ?t 3) :strength :strong)))
                      (query-best (jobs :facts '() :complete-p nil) '(job ?j ?t) '(:minimize ?t))
                      (query-best (jobs :script (list (cons 0 (stop-with-nothing)) (cons 5 (stop-with-nothing))
                                                      (cons 30 (stop-with-nothing))))
                                  '(job ?j ?t) '(:minimize ?t))))
    (ok (member (op:solution-status (best-answer-solution best)) '(:infeasible :budget)))
    (ok (not (accepted-p (best-answer-solution best))))))

;;; Strengths

(defparameter *early* '((:constraint early (<= ?t 3) :strength :strong)))

(deftest a-soft-constraint-ranks-and-removes-nothing
  (let ((optima (query-optima (jobs) '(job ?j ?t) '(:maximize ?t) :soft *early*)))
    (ok (equal '((job a 3) (job b 5) (job c 30)) (mapcar #'optimum-atom optima)))
    (ok (equal '(() ((early . 2)) ((early . 27)))
               (mapcar (lambda (o) (op:solution-violations (optimum-solution o))) optima)))
    (ok (every (lambda (o) (equal :optimal (op:solution-status (optimum-solution o)))) optima)))
  (ok (equal '((:optimal 3 nil) (a) ()) (summary (query-best (jobs) '(job ?j ?t) '(:maximize ?t) :soft *early*)))))

(deftest-parametrize levels-rank-the-answers-before-the-objective
    ((soft levels objective expected)
     :rows '(;; far from 25: b by 5, c by 5, a by 15
             (((:constraint x (= ?t 25) :strength :weak)) nil nil ((:optimal nil nil) (b c) ()))
             (((:constraint x (= ?t 25) :strength :weak)) nil (:minimize ?t) ((:optimal 20 nil) (b) ()))
             ;; no weight of a weaker level outweighs a stronger one
             (((:constraint x (<= ?t 0) :strength :strong) (:constraint y (>= ?t 40) :strength (:weak 1000))) nil nil
              ((:optimal nil nil) (a) ()))
             (((:constraint x (<= ?t 0) :strength :strong) (:constraint y (>= ?t 40) :strength (:strong 1000))) nil nil
              ((:optimal nil nil) (c) ()))
             (((:constraint x (<= ?t 0) :strength :low) (:constraint y (>= ?t 40) :strength (:high 1/1000)))
              (:high :low) (:minimize ?t) ((:optimal 40 nil) (c) ()))))
  (ok (equal expected (summary (query-best (jobs) '(job ?j ?t) objective :soft soft :levels levels)))))

(deftest strengths-and-what-is-not-proven
  ;; optimize-protocol has no bound for a problem with soft rows: an unproven answer might always be better
  (ok (equal '((:feasible 5 nil) (b) (a))
             (summary (query-best (jobs :script (list (cons 0 (stop-with-nothing)))) '(job ?j ?t) '(:minimize ?t)
                                  :soft *early*))))
  ;; unless every level is at 0 and there is no objective: nothing is better than that
  (dolist (complete-p '(t nil))
    (ok (equal '((:optimal nil nil) (a) ())
               (summary (query-best (jobs :script (list (cons 0 #'stop-unproven)) :complete-p complete-p)
                                    '(job ?j ?t) nil :soft *early*)))))
  (ok (equal '((:feasible nil nil) (b) ())
             (summary (query-best (jobs :facts (rest *jobs*) :complete-p nil) '(job ?j ?t) nil :soft *early*)))))

(defparameter *open-ends*
  '((:constrained (yield u ?x ?y) (>= ?x 10) (<= ?x 20))
    (:constrained (yield v ?x ?y) (>= ?x 0) (<= ?x 5) (>= ?y 0) (<= ?y 7)))
  "The second number of u has no bound, and no constraint mentions it.")

(deftest-parametrize an-unbounded-answer-is-the-best-only-if-no-level-is-worse
    ((relation complete-p expected)
     :rows '(((>= ?x 8) t ((:unbounded nil nil) (u) ()))
             ((>= ?x 30) t ((:unbounded nil nil) (u) ()))
             ;; v meets it and u does not
             ((<= ?x 8) t ((:optimal 7 nil) (v) ()))
             ;; at 0 nothing that was not derived is better; above 0 something may be
             ((>= ?x 8) nil ((:unbounded nil nil) (u) ()))
             ((>= ?x 30) nil ((:feasible 0 nil) (u) ()))))
  (let* ((program (stand-in-program :facts *open-ends* :backend (stand-in :complete-p complete-p)))
         (soft (list (list :constraint 'enough relation :strength :medium)))
         (best (query-best program '(yield ?i ?x ?y) '(:maximize ?y) :soft soft)))
    (ok (equal '(:unbounded :optimal)
               (mapcar (lambda (o) (op:solution-status (optimum-solution o)))
                       (query-optima program '(yield ?i ?x ?y) '(:maximize ?y) :soft soft))))
    (ok (equal expected (summary best)))
    (when (eq :feasible (first (first expected)))
      (ok (equal '((enough . 10)) (op:solution-violations (best-answer-solution best)))))))

(deftest acceptance-criteria-name-a-soft-constraint-by-its-id
  (let ((solution (best-answer-solution (query-best (jobs :facts (rest *jobs*)) '(job ?j ?t) nil :soft *early*))))
    (ok (equal '((early . 2)) (op:solution-violations solution)))
    (ok (accepted-p solution))
    (ok (accepted-p solution :facts '((:at-most :row early 5))))
    (ok (not (accepted-p solution :facts '((:at-most :row early 4)))))))

;;; The store and one fact

(deftest the-optimum-over-a-fact-with-strengths
  (let ((f (fact '(job ?t) '(>= ?t 5) '(<= ?t 20)))
        (store (exact-store)))
    (let ((solution (fact-optimum f :maximize '?t :store store :soft *early*)))
      (ok (equal '(:optimal 5 nil) (status-of solution)))
      (ok (equal '((early . 2)) (op:solution-violations solution))))
    (ok (equal '(:optimal 20 nil)
               (status-of (fact-optimum f :maximize '?t :store store :levels '(:high :low)
                                          :soft '((:constraint a (<= ?t 3) :strength :low)
                                                  (:constraint b (>= ?t 30) :strength :high))))))
    (ok (equal '(:optimal 20 20) (status-of (fact-optimum f :maximize '?t :store store :soft '()))))
    (ok (refused :malformed '(<= ?t 3) (fact-optimum f :maximize '?t :store store :soft '((<= ?t 3)))))
    (ok (refused :non-linear '(<= ?u 3)
          (fact-optimum f :maximize '?t :store store
                          :soft '((:constraint a (<= ?u 3) :strength :strong)))))))

(deftest store-solve-is-the-one-question
  (let* ((store (exact-store))
         (constraints '((>= ?t 5) (<= ?t 20)))
         (solution (store-solve store constraints '(:maximize ?t) :soft *early*)))
    (ok (equal '(:optimal 5 nil) (status-of solution)))
    (ok (equal '((t . 5)) (op:solution-values solution)))
    (ok (equal '(:optimal 20 20) (status-of (store-solve store constraints '(:maximize ?t)))))
    (ok (equal '(:optimal nil nil) (status-of (store-solve store constraints nil :soft *early*))))
    (ok (eq :infeasible (op:solution-status (store-solve store '((>= ?t 5) (<= ?t 4)) nil :soft *early*))))
    (ok (eq :infeasible (op:solution-status (store-solve store '((:integer 1/2) (>= ?t 5)) nil :soft *early*))))
    (ok (eq :budget (op:solution-status (store-solve store constraints '(:maximize ?t) :soft *early* :budget 0))))
    ;; integer variables stay integers in every stage: 15/2 is half a unit from 7 and from 8
    (ok (equal '((near . 1))
               (op:solution-violations
                (store-solve store '((:integer ?t) (<= (* 2 ?t) 15) (>= ?t 0)) nil
                             :soft '((:constraint near (= (* 2 ?t) 15) :strength :strong))))))))

(deftest a-store-of-another-class-has-no-strengths-by-itself
  ;; the counting store of the suite has a method on STORE-OPTIMIZE and none on STORE-SOLVE
  (let ((store (make-counting-store))
        (constraints '((>= ?t 5) (<= ?t 20))))
    (ok (equal '(:optimal 20 20) (status-of (store-solve store constraints '(:maximize ?t)))))
    (ok (equal (list :strengths *early*)
               (multiple-value-list
                (unsupported-feature (store-solve store constraints '(:maximize ?t) :soft *early*)))))
    (ok (eq :strengths (unsupported-feature (store-solve store constraints nil :soft *early*))))))

(deftest a-question-with-strengths-goes-to-the-exact-backend
  (multiple-value-bind (store exact zero-one) (two-backends)
    (let ((constraints '((:boolean ?a) (:boolean ?b) (>= (+ ?a ?b) 1))))
      (ok (eql 1 (op:solution-objective (store-solve store constraints '(:minimize (+ ?a ?b))))))
      (ok (= 0 (counting-backend-integer-searches exact)))
      (ok (= 1 (counting-backend-integer-searches zero-one)))
      (ok (eql 2 (op:solution-objective
                  (store-solve store constraints '(:minimize (+ ?a ?b))
                               :soft '((:constraint both (>= (+ ?a ?b) 2) :strength :strong))))))
      (ok (plusp (counting-backend-integer-searches exact)))
      (ok (= 1 (counting-backend-integer-searches zero-one))))))

;;; Answers as data

(deftest an-optimum-as-a-form
  (let ((forms (mapcar #'optimum-form (query-optima (jobs :script (list (cons 0 (stop-with-nothing 0))))
                                                    '(job ?j ?t) '(:maximize ?t) :where '((<= ?t 25))))))
    (ok (equal '((:answer (:constrained (job a ?t) (>= ?t 0) (<= ?t 10)) :atom nil :status :budget :value nil :bound 0
                  :gap nil :violations nil)
                 (:answer (:constrained (job b ?t) (>= ?t 5) (<= ?t 20)) :atom (job b 20) :status :optimal :value 20
                  :bound 20 :gap 0 :violations nil))
               forms))))

(deftest a-best-answer-as-a-form
  (let* ((program (jobs :script (list (cons 0 (stop-with-nothing 2)))))
         (best (query-best program '(job ?j ?t) '(:minimize ?t)))
         (form (best-answer-form best)))
    (ok (equal (list :status :feasible :value 5 :bound 2 :gap 3 :complete-p t
                     :optima (mapcar #'optimum-form (best-answer-optima best))
                     :undecided (mapcar #'optimum-form (best-answer-undecided best)))
               form))
    (ok (equal form (let ((*package* (find-package '#:constraint-logic-protocol/tests)))
                      (read-from-string (prin1-to-string form)))))
    (ok (equal '(:status :infeasible :value nil :bound nil :gap nil :complete-p t :optima nil :undecided nil)
               (best-answer-form (query-best program '(job z ?t) '(:minimize ?t)))))
    (ok (equal '((early . 2))
               (getf (first (getf (best-answer-form (query-best (jobs :facts (rest *jobs*)) '(job ?j ?t) nil
                                                                :soft *early*))
                                  :optima))
                     :violations)))))
