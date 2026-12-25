(in-package #:constraint-logic-protocol/tests)

;;; What the independent review of constraint-logic-backend-datalog 0.1.0 found in the protocol, and the
;;; decisions on it: constraint-logic-protocol 0.1.1.

;;; NOT and the built-ins are read by name, as logic-protocol reads them; RULE-BODY is normalised

(deftest rule-body-has-cl-not-and-the-cl-operators
  (let* ((form '(rule (h ?x) :- (g ?x) (:not (b ?x)) (:<= ?x 1) (:/= ?x 0) (:= ?x ?x) (:< ?x 9) (:> ?x -9)
                 (:>= ?x -1)))
         (rule (parse-rule form)))
    (ok (equal (rule-body rule)
               '((g ?x) (not (b ?x)) (<= ?x 1) (/= ?x 0) (= ?x ?x) (< ?x 9) (> ?x -9) (>= ?x -1))))
    (ok (eq (first (second (rule-body rule))) 'cl:not))
    (ok (eq (first (third (rule-body rule))) 'cl:<=))
    ;; the form stays as it was given
    (ok (eq (rule-form rule) form))
    (ok (equal (fifth (rule-form rule)) '(:not (b ?x))))))

(deftest a-rule-written-with-cl-names-reads-as-before
  (let ((rule (parse-rule '(rule (h ?x) :- (g ?x) (not (b ?x)) (<= ?x 1)))))
    (ok (equal (rule-body rule) '((g ?x) (not (b ?x)) (<= ?x 1))))))

(deftest-parametrize safety-reads-not-and-the-built-ins-by-name
    ((form)
     :rows '(((rule (h ?x) :- (g ?x) (:not (b ?y))))
             ((rule (h ?x ?y) :- (g ?x) (:not (b ?y))))
             ((rule (h ?x) :- (:not (b ?x)) (:where (>= ?x 0))))
             ((rule (h ?x) :- (g ?x) (:< ?y 3)))
             ((rule (h ?x) :- (:= ?x 3) (:where (>= ?x 0))))))
  (multiple-value-bind (reason error-form) (syntax-reason (parse-rule form))
    (ok (eq reason :unsafe))
    (ok (equal error-form form))))

(deftest a-comparison-named-by-a-keyword-is-no-string-built-in
  (ok (typep (parse-rule '(rule (h ?x) :- (g ?x) (:<= ?x 1))) 'rule))
  (multiple-value-bind (feature error-form)
      (unsupported-feature (parse-rule '(rule (p ?s) :- (name ?s) (:glob "a*" ?s))))
    (ok (eq feature :string-builtins))
    (ok (equal error-form '(:glob "a*" ?s)))))

(deftest a-negated-atom-over-the-relation-where-is-malformed-by-name
  (ok (eq (syntax-reason (parse-rule '(rule (h ?x) :- (g ?x) (:not (:where ?x))))) :malformed)))

(deftest the-program-checks-read-not-and-the-built-ins-by-name
  ;; the literal of the condition is the literal as it was given
  (multiple-value-bind (feature error-form)
      (unsupported-feature
        (stand-in-program :rules '((rule (h ?x) :- (c ?x) (:not (b ?x))))
                          :facts '((:constrained (c ?v) (>= ?v 0)) (b 1))))
    (ok (eq feature :constraint-negation))
    (ok (equal error-form '(:not (b ?x)))))
  (multiple-value-bind (feature error-form)
      (unsupported-feature
        (stand-in-program :rules '((rule (h ?x) :- (c ?x) (:<= ?x 1)))
                          :facts '((:constrained (c ?v) (>= ?v 0)))))
    (ok (eq feature :constraint-builtin))
    (ok (equal error-form '(:<= ?x 1))))
  ;; and a negation over ground facts is accepted
  (ok (typep (stand-in-program :rules '((rule (h ?x) :- (g ?x) (:not (b ?x)))) :facts '((g 1) (b 1)))
             'program)))

;;; What a backend needs of a rule

(deftest negated-literal-p-goes-by-the-name
  (ok (negated-literal-p '(not (b ?x))))
  (ok (negated-literal-p '(:not (b ?x))))
  (let ((body (rule-body (parse-rule '(rule (h ?x) :- (g ?x) (:not (b ?x)) (not (c ?x)) (:/= ?x 1))))))
    (ok (equal (mapcar #'negated-literal-p body) '(nil t t nil))))
  (ok (not (negated-literal-p '(b ?x))))
  (ok (not (negated-literal-p '(<= ?x 1))))
  (ok (not (negated-literal-p '?x))))

(deftest rule-logic-rule-is-the-ordinary-part
  (let* ((rules (mapcar #'parse-rule
                        '((rule (free ?x) :- (candidate ?x) (:where (>= ?x 0)) (:not (taken ?x)))
                          (rule (taken ?x) :- (range ?lo ?hi ?x) (:where (<= ?lo ?hi))))))
         (ordinary (mapcar #'rule-logic-rule rules)))
    (ok (equal (lp:rule-head (first ordinary)) '(free ?x)))
    ;; logic-protocol's rule, without the :where literals, its literals as they were given
    (ok (equal (lp:rule-body (first ordinary)) '((candidate ?x) (:not (taken ?x)))))
    (ok (equal (lp:rule-body (second ordinary)) '((range ?lo ?hi ?x))))
    (ok (eq (lp:rule-kind (first ordinary)) :normal))
    ;; what LOGIC-PROTOCOL:STRATIFY takes: taken is below free
    (let ((strata (lp:stratify ordinary)))
      (ok (< (position 'taken strata :test #'member) (position 'free strata :test #'member))))))

;;; CALL-DECIDING: a store question under the budget condition

(defun deciding-question (decides-at asked)
  "A question for CALL-DECIDING that is decided, with the answer :yes, when its budget is DECIDES-AT; ASKED,
a cons, collects the budgets it was asked with, the latest first."
  (lambda (budget)
    (push budget (car asked))
    (if (eql budget decides-at) (values :yes t) (values :guess nil))))

(deftest call-deciding-returns-a-decided-answer-without-a-signal
  (let ((asked (list '())))
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (call-deciding (exact-store 5) (deciding-question nil asked))))
      (ok (equal values '(:yes t)))
      (ok (null signals))
      ;; the first question is asked with no budget: the store's own
      (ok (equal (car asked) '(nil))))))

(deftest call-deciding-signals-and-returns-undecided-when-nobody-answers
  (let ((asked (list '())))
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (call-deciding (exact-store 5) (deciding-question 7 asked))))
      (ok (equal values '(nil nil)))
      (ok (equal signals '((:store 5))))
      (ok (equal (car asked) '(nil))))))

(deftest call-deciding-asks-again-with-the-allowance
  (let ((asked (list '())))
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (call-deciding (exact-store 5) (deciding-question 7 asked))) 7)
      (ok (equal values '(:yes t)))
      (ok (equal signals '((:store 5))))
      (ok (equal (car asked) '(7 nil)))))
  ;; an allowance that is not enough: the question is signalled again, with the store's budget
  (let ((asked (list '()))
        (allowances (list 3 7))
        (signals 0))
    (ok (equal (multiple-value-list
                (handler-bind ((constraint-logic-budget-exceeded
                                 (lambda (c)
                                   (incf signals)
                                   (store-value (pop allowances) c))))
                  (call-deciding (exact-store 5) (deciding-question 7 asked))))
               '(:yes t)))
    (ok (= signals 2))
    (ok (equal (car asked) '(7 3 nil)))))

(deftest call-deciding-checks-the-allowance
  (ok (signals (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (store-value :plenty c))))
                 (call-deciding (exact-store 5) (deciding-question 7 (list '()))))
               'type-error)))

;;; The size limit on the numbers of derived facts

(deftest the-default-size-limit
  (ok (eql *constraint-logic-size-limit* 1024)))

(deftest fact-size-is-the-largest-integer-length
  (ok (eql (fact-size (fact '(p a "s" :k))) 0))
  (ok (eql (fact-size (fact '(p ?x))) 0))
  ;; the denominator of an integer is 1
  (ok (eql (fact-size (fact '(p 0))) 1))
  (ok (eql (fact-size (fact '(p 1))) 1))
  (ok (eql (fact-size (fact '(p 255 a))) 8))
  (ok (eql (fact-size (fact '(p 256 a))) 9))
  ;; a denominator counts as a numerator does
  (ok (eql (fact-size (fact '(p 1/1024))) 11))
  ;; the constraints count, coefficients inside expressions included
  (ok (eql (fact-size (fact '(p ?x 3) '(<= ?x 255) '(>= (* 1/1024 ?x) -3))) 11))
  (ok (eql (fact-size (fact '(p ?x ?y) '(<= (+ (* 65536 ?x) ?y) 7))) 17))
  (ok (eql (fact-size (fact '(p ?x) (list '<= '?x (expt 2 2000)))) 2001)))

(deftest the-size-reason-of-the-budget-condition
  (ok (null (signal-budget-exceeded :size 1024)))
  (let ((seen '()))
    (ok (eql (handler-bind ((constraint-logic-budget-exceeded
                              (lambda (c)
                                (push (list (constraint-logic-budget-exceeded-reason c)
                                            (constraint-logic-budget-exceeded-budget c))
                                      seen)
                                (store-value 4096 c))))
               (signal-budget-exceeded :size 1024))
             4096))
    (ok (equal seen '((:size 1024)))))
  (ok (search ":SIZE" (documentation 'constraint-logic-budget-exceeded-reason 'function)))
  (ok (search ":SIZE" (documentation 'signal-budget-exceeded 'function))))

;;; A why-not that the backend could not decide

(defclass answering-backend (stand-in-backend)
  ((answer :initarg :answer :reader answering-backend-answer
           :documentation "A function of the atom: the values BACKEND-WHY-NOT returns."))
  (:documentation "A stand-in backend whose BACKEND-WHY-NOT returns what ANSWER returns."))

(defmethod backend-why-not ((backend answering-backend) model rules atom store)
  (declare (ignore model rules store))
  (funcall (answering-backend-answer backend) atom))

(defun answering-program (answer)
  (stand-in-program :backend (make-instance 'answering-backend :answer answer) :facts '((n 1))))

(deftest an-undecided-why-not-of-the-backend-is-passed-on
  (let ((program (answering-program (lambda (atom) (declare (ignore atom)) (values nil nil)))))
    (ok (equal (multiple-value-list (why-not program '(n 2))) '(nil nil)))
    (ok (equal (multiple-value-list (explain program '(n 2))) '(nil nil)))
    ;; an atom that holds does not reach the backend
    (ok (equal (multiple-value-list (why-not program '(n 1))) '(nil t)))))

(deftest a-decided-why-not-of-the-backend
  (let ((program (answering-program (lambda (atom) (values (make-why-not :fact atom) t)))))
    (multiple-value-bind (answer decided-p) (why-not program '(n 2))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))
    (multiple-value-bind (answer decided-p) (explain program '(n 2))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))))

(deftest a-backend-that-returns-the-why-not-alone-has-decided
  (let ((program (answering-program (lambda (atom) (make-why-not :fact atom)))))
    (multiple-value-bind (answer decided-p) (why-not program '(n 2))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))
    (multiple-value-bind (answer decided-p) (explain program '(n 2))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))))

;;; The reason :incomplete

(deftest the-reason-incomplete-is-data
  (let* ((rule (parse-rule '(rule (p ?x) :- (p ?y) (:where (= ?x (+ ?y 1))))))
         (reason (make-reason :rule rule :kind :incomplete)))
    (ok (eq (reason-kind reason) :incomplete))
    (ok (eq (reason-rule reason) rule))
    (ok (null (reason-literal reason)))
    (ok (null (reason-index reason)))
    (ok (null (reason-core reason))))
  (ok (search ":INCOMPLETE" (documentation 'reason 'structure))))

;;; The versions

(deftest the-systems-are-0-2-0
  (dolist (system '("constraint-logic-protocol" "constraint-logic-protocol/conformance"
                    "constraint-logic-protocol/tests"))
    (ok (equal (asdf:component-version (asdf:find-system system)) "0.2.0"))))
