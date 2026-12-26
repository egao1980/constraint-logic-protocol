(in-package #:constraint-logic-protocol/tests)

;;; What the independent review of CL2 found, and what it saw no test for.

(defun circular (&rest elements)
  "The endless list of ELEMENTS over and over."
  (let ((list (copy-list elements)))
    (setf (cdr (last list)) list)))

(deftest a-circular-pattern-is-malformed
  (let ((pattern (circular 'job '?t))
        (program (jobs)))
    (dolist (ask (list (lambda () (query program pattern))
                       (lambda () (holds-p program pattern))
                       (lambda () (query-optima program pattern '(:minimize 1)))
                       (lambda () (query-best program pattern '(:minimize 1)))))
      (multiple-value-bind (reason form) (syntax-reason (funcall ask))
        (ok (eq :malformed reason))
        (ok (eq pattern form))))))

(deftest circular-lists-in-a-soft-question-are-malformed
  (let ((element (list :constraint 'x '(<= ?t 3) :strength (list :strong (circular 1 2)))))
    (multiple-value-bind (reason form)
        (syntax-reason (query-best (jobs) '(job ?j ?t) '(:minimize ?t) :soft (list element)))
      (ok (eq :malformed reason))
      (ok (eq element form))))
  (dolist (keys (list (list :soft (circular '(:constraint x (<= ?t 3) :strength :strong)))
                      (list :soft *early* :levels (circular :strong :weak))
                      (list :soft (list (list :constraint 'x (circular '<= '?t) :strength :strong)))
                      (list :soft (list (list :constraint 'x (list '<= (circular '+ '?t) 3) :strength :strong)))))
    (ok (eq :malformed (syntax-reason (apply #'query-best (jobs) '(job ?j ?t) '(:minimize ?t) keys)))))
  (dolist (objective (list (circular :minimize '?t) (list :minimize (circular '+ '?t))))
    (ok (eq :malformed (syntax-reason (query-best (jobs) '(job ?j ?t) objective))))))

(deftest two-variables-with-one-plain-name-are-refused
  (let* ((here '?list)
         (there (intern "?LIST" '#:constraint-logic-protocol/conformance))
         (program (stand-in-program :facts '((:constrained (p ?x ?y) (>= ?x 0) (>= ?y 1))))))
    ;; both are CL:LIST without the question mark
    (ok (not (eq here there)))
    (dolist (ask (list #'query-optima #'query-best))
      (multiple-value-bind (feature form)
          (unsupported-feature (funcall ask program (list 'p here there) (list :minimize here)))
        (ok (eq :variable-name feature))
        (ok (eq there form))))))

(deftest a-proven-tie-gives-the-solution-of-the-relation
  ;; a and b both meet the soft constraint; the solution of a, which comes first, is not exact
  (let* ((program (jobs :facts '((:constrained (job a ?t) (>= ?t 0) (<= ?t 10))
                                 (:constrained (job b ?t) (>= ?t 2) (<= ?t 10)))
                        :script (list (cons 0 #'inexact))))
         (best (query-best program '(job ?j ?t) nil :soft *early*)))
    (ok (equal '((:optimal nil nil) (a b) (a)) (summary best)))
    (ok (eq (best-answer-solution best) (optimum-solution (second (best-answer-optima best)))))
    (ok (op:solution-proven-p (best-answer-solution best)))))

(deftest the-problem-of-a-relation-with-no-answer-cannot-hold
  (let ((solution (best-answer-solution (query-best (jobs) '(job z ?t) '(:minimize ?t) :soft *early*))))
    (ok (eq :infeasible (op:solution-status solution)))
    (ok (eq :infeasible (op:solution-status (op:solve (op:solution-problem solution) :backend (simplex)))))))

(deftest what-an-unbounded-answer-says-of-its-strengths
  ;; an unbounded solution has no point and so no violations; the question without the objective has them
  (let* ((program (stand-in-program :facts '((:constrained (yield u ?x ?y) (>= ?x 0) (<= ?x 3)))))
         (soft '((:constraint wide (>= ?x 5) :strength :strong))))
    (flet ((form (objective) (best-answer-form (query-best program '(yield ?i ?x ?y) objective :soft soft))))
      (ok (eq :unbounded (getf (form '(:maximize ?y)) :status)))
      (ok (equal '((wide . 2)) (getf (first (getf (form nil) :optima)) :violations))))))
