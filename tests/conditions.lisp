(in-package #:constraint-logic-protocol/tests)

;;; The conditions, their readers and restarts.

(deftest the-condition-types
  (ok (subtypep 'constraint-logic-error 'error))
  (dolist (name '(constraint-logic-syntax-error constraint-logic-unsupported
                  constraint-logic-unbounded-recursion constraint-logic-no-backend))
    (ok (subtypep name 'constraint-logic-error) (format nil "~(~A~) is a constraint-logic-error" name)))
  ;; the budget is not an error: nobody has to handle it
  (ok (subtypep 'constraint-logic-budget-exceeded 'condition))
  (ng (subtypep 'constraint-logic-budget-exceeded 'error))
  (ng (subtypep 'constraint-logic-budget-exceeded 'warning))
  ;; they are not conditions of the two protocols below
  (ng (subtypep 'constraint-logic-error 'lp:logic-error))
  (ng (subtypep 'constraint-logic-error 'op:optimize-error)))

(deftest conditions-print-a-report
  (flet ((report (thunk)
           (handler-case (progn (funcall thunk) "")
             (constraint-logic-error (c) (princ-to-string c)))))
    (dolist (text (list (report (lambda () (parse-rule '(rule (p ?x ?y) :- (q ?x)))))
                        (report (lambda () (parse-rule '(rule (p ?x) :- (q ?x) (:where (< ?x 1))))))
                        (report (lambda () (stand-in-program :rules (list *counting-rule*) :facts '((n 0))
                                                             :termination :static)))
                        (report (lambda () (let ((*constraint-logic-backend* nil))
                                             (make-program :facts '((p 1)) :store (exact-store)))))))
      (ok (plusp (length text))))))

;;; USE-BACKEND

(deftest use-backend-without-its-restart-returns-nil
  (ok (null (use-backend (stand-in))))
  (ok (null (use-backend (stand-in) nil))))

(deftest use-backend-invokes-the-restart-of-its-condition
  (let ((*constraint-logic-backend* nil)
        (backend (stand-in))
        (found '()))
    (let ((program (handler-bind ((constraint-logic-no-backend
                                    (lambda (c)
                                      (push (and (find-restart 'use-backend c) t) found)
                                      (use-backend backend c))))
                     (make-program :facts '((p 1)) :store (exact-store)))))
      (ok (equal found '(t)))
      (ok (eq (program-backend program) backend)))))

(deftest use-backend-is-not-optimize-protocols
  ;; the two restarts have different names: a handler for one does not answer the other
  (ng (eq 'use-backend 'op:use-backend))
  (let ((*constraint-logic-backend* nil))
    (ok (signals (handler-bind ((constraint-logic-no-backend
                                  (lambda (c) (op:use-backend (simplex) c))))
                   (make-program :facts '((p 1)) :store (exact-store)))
                 'constraint-logic-no-backend))))

;;; SIGNAL-BUDGET-EXCEEDED

(deftest signal-budget-exceeded-returns-nil-when-nobody-handles-it
  (ok (null (signal-budget-exceeded :steps 5)))
  (ok (null (signal-budget-exceeded :store 0))))

(deftest signal-budget-exceeded-signals-the-condition-inside-store-value
  (let ((seen '()))
    (let ((allowance (handler-bind ((constraint-logic-budget-exceeded
                                      (lambda (c)
                                        (push (list (constraint-logic-budget-exceeded-reason c)
                                                    (constraint-logic-budget-exceeded-budget c)
                                                    (and (find-restart 'store-value c) t))
                                              seen)
                                        (store-value 7 c))))
                       (signal-budget-exceeded :steps 5))))
      (ok (eql allowance 7))
      (ok (equal seen '((:steps 5 t)))))
    (ok (eql 1000 (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (store-value 1000 c))))
                    (signal-budget-exceeded :store 0))))))

(deftest a-handler-that-declines-leaves-the-budget-unhandled
  (let ((count 0))
    (ok (null (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (declare (ignore c)) (incf count))))
                (signal-budget-exceeded :steps 3))))
    (ok (= count 1))))

(deftest the-budget-condition-is-signalled-not-raised
  ;; HANDLER-CASE sees it, and with no handler nothing happens
  (ok (eq :seen (handler-case (progn (signal-budget-exceeded :steps 1) :returned)
                  (constraint-logic-budget-exceeded () :seen))))
  (ok (eq :returned (handler-case (progn (signal-budget-exceeded :steps 1) :returned)
                      (error () :error)))))

;;; Readers of the errors

(deftest syntax-error-readers
  (handler-case (progn (parse-rule '(rule (p ?x ?y) :- (q ?x))) (fail "no error"))
    (constraint-logic-syntax-error (c)
      (ok (eq (constraint-logic-syntax-error-reason c) :unsafe))
      (ok (equal (constraint-logic-syntax-error-form c) '(rule (p ?x ?y) :- (q ?x)))))))

(deftest unsupported-readers
  (handler-case (progn (parse-rule '(rule (p ?x) :- (q ?x) (:where (/= ?x 1)))) (fail "no error"))
    (constraint-logic-unsupported (c)
      (ok (eq (constraint-logic-unsupported-feature c) :strict-inequality))
      (ok (equal (constraint-logic-unsupported-form c) '(/= ?x 1))))))

(deftest unbounded-recursion-readers
  (let ((seen '()))
    (block nil
      (handler-bind ((constraint-logic-unbounded-recursion
                       (lambda (c)
                         (push (list (constraint-logic-unbounded-recursion-relations c)
                                     (and (find-restart 'continue c) t))
                               seen)
                         (return))))
        (stand-in-program :rules *reach-rules* :facts '((start a) (edge a b 3)) :termination :static)))
    (ok (equal seen '(((reach) t))))))
