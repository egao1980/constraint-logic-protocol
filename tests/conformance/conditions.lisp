(in-package #:constraint-logic-protocol/conformance)

;;; Conditions and restarts, on the backend under test.

(defun program-state (program)
  (list (fact-forms (program-base-facts program))
        (fact-forms (program-facts program))
        (multiple-value-list (program-termination program))
        (program-complete-p program)
        (program-steps program)))

(deftest the-backend-under-test
  (ok (typep *backend* 'constraint-logic-backend))
  (ok (listp (backend-capabilities *backend*)))
  (ok (every #'keywordp (backend-capabilities *backend*))))

(deftest termination-static-refuses-and-continue-runs-under-the-budget
  (ok (signals (setf *sink* (program :rules (list *counting-rule*) :facts '((n 0)) :termination :static))
               'constraint-logic-unbounded-recursion))
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (handler-bind ((constraint-logic-unbounded-recursion
                         (lambda (c) (invoke-restart (find-restart 'continue c)))))
          (program :rules (list *counting-rule*) :facts '((n 0)) :termination :static :budget 4)))
    (ok (equal signals '((:steps 4))))
    (ok (equal (patterns program) (counted-up-to 4)))
    (ok (null (program-complete-p program))))
  ;; a static program is accepted and complete
  (let ((program (program :rules *panel-rules* :facts *panel-facts* :termination :static)))
    (ok (eq (program-complete-p program) t))
    (ok (= 14 (length (program-facts program))))))

(deftest use-backend-supplies-the-backend
  (let ((*constraint-logic-backend* nil)
        (backend *backend*))
    (ok (signals (setf *sink* (make-program :rules *closure-rules* :facts *graph-facts* :store (exact-store)))
                 'constraint-logic-no-backend))
    (let ((program (handler-bind ((constraint-logic-no-backend (lambda (c) (use-backend backend c))))
                     (make-program :rules *closure-rules* :facts *graph-facts* :store (exact-store)))))
      (ok (eq (program-backend program) backend))
      (ok (equal (patterns program) (oracle-facts *closure-rules* *graph-facts*))))))

(deftest the-backend-is-the-default-when-bound
  (let* ((*constraint-logic-backend* *backend*)
         (program (make-program :rules *panel-rules* :facts *panel-facts* :store (exact-store))))
    (ok (eq (program-backend program) *backend*))
    (ok (= 14 (length (program-facts program))))))

(deftest a-write-that-is-refused-leaves-the-program-as-it-was
  (let* ((program (program :rules '((rule (free ?x) :- (candidate ?x) (not (taken ?x)))
                                    (rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                           :facts '((range 5 9) (candidate 1) (candidate 7))))
         (before (program-state program)))
    ;; a candidate with a variable would make the negation one of a constraint variable
    (ok (signals (assert-fact program '(candidate ?x) :where '((>= ?x 0))) 'constraint-logic-unsupported))
    (ok (equal (program-state program) before))
    (ok (signals (assert-fact program '(range ?x 3) :where '((>= ?x 4) (<= ?x 2))) 'constraint-logic-syntax-error))
    (ok (equal (program-state program) before))
    (assert-fact program '(candidate 12))
    (ok (equal (patterns program 'free) '((free 1) (free 12))))))

(deftest a-write-under-termination-static-is-checked-again
  (let* ((program (program :rules *closure-rules* :facts '((edge 1 2) (edge 2 3)) :termination :static))
         (before (program-state program)))
    (ok (signals (assert-fact program '(edge ?x 5) :where '((>= ?x 0) (<= ?x 1)))
                 'constraint-logic-unbounded-recursion))
    (ok (equal (program-state program) before))
    (handler-bind ((constraint-logic-unbounded-recursion
                     (lambda (c) (invoke-restart (find-restart 'continue c)))))
      (assert-fact program '(edge ?x 5) :where '((>= ?x 0) (<= ?x 1)) :budget 20))
    (ok (eq (program-complete-p program) t))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (path))))
    (ok (same-facts-p (program-facts program :relation 'path)
                      (list (fact '(path 1 2)) (fact '(path 2 3)) (fact '(path 1 3))
                            (fact '(path ?x 5) '(>= ?x 0) '(<= ?x 1)))))))

(deftest asserting-and-retracting-give-the-model-back
  (let* ((program (panels))
         (before (program-state program)))
    (assert-fact program '(min-width side 100))
    (ok (= 5 (length (program-facts program :relation 'fits))))
    (ok (eq t (holds-p program '(fits side left 150))))
    (retract-fact program '(min-width side 100))
    (ok (equal (program-state program) before))
    (ok (null (holds-p program '(fits side left 150))))))

(deftest errors-are-signalled-before-the-backend-evaluates
  (ok (signals (setf *sink* (program :rules '((rule (p ?x ?y) :- (q ?x))) :facts '((q 1))))
               'constraint-logic-syntax-error))
  (ok (signals (setf *sink* (program :rules '((rule (p ?x) :- (q ?x) (:where (< ?x 1)))) :facts '((q 1))))
               'constraint-logic-unsupported))
  (ok (signals (setf *sink* (program :rules '((rule (p ?x) :- (d ?x) (not (q ?x)))
                                              (rule (q ?x) :- (d ?x) (not (p ?x))))
                                     :facts '((d 1))))
               'lp:logic-unstratifiable))
  (ok (signals (setf *sink* (holds-p (panels) '(fits nav left ?w))) 'constraint-logic-syntax-error)))
