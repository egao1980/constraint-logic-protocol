(in-package #:constraint-logic-protocol/tests)

;;; What the independent review of 0.1.0 found, and the decisions taken on its contract questions: one test or
;;; more per item. The helpers are those of the other files.

(defun refused-p (kind form thunk)
  "True when THUNK is refused with KIND carrying FORM: the feature of a CONSTRAINT-LOGIC-UNSUPPORTED for
:STRICT-INEQUALITY, else the reason of a CONSTRAINT-LOGIC-SYNTAX-ERROR."
  (multiple-value-bind (what carried)
      (if (eq kind :strict-inequality)
          (call-for-unsupported-feature thunk)
          (call-for-syntax-reason thunk))
    (and (eq what kind) (equal carried form))))

(defmacro refused (kind form &body body)
  `(refused-p ,kind ,form (lambda () ,@body)))

(defun review-random (seed)
  "A function of N that returns the next number below N of a fixed sequence."
  (let ((state seed))
    (lambda (n)
      (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
      (mod (ash state -8) n))))

(defun only-store-signals-p (signals budget)
  "True when SIGNALS, of CALL-RECORDING-BUDGETS, are one or more (:store BUDGET)."
  (and signals (every (lambda (s) (equal s (list :store budget))) signals) t))

;;; D1: a variable of a fact stands for a number only

(deftest a-fact-variable-takes-no-symbol-through-a-query-variable
  (let ((program (stand-in-program :facts '((s ?x ?x)))))
    (ok (null (answers program '(s ?x foo))))
    (ok (null (answers program '(s foo ?x))))
    (ok (null (answers program '(s ?x "wide"))))
    (ok (null (answers program '(s :k ?x))))
    (ok (null (answers program '(s ?x :k))))
    (ok (null (holds-p program '(s foo foo))))
    ;; a number is taken, in either order
    (ok (equal (answers program '(s ?x 3)) '(((s 3 3)))))
    (ok (equal (answers program '(s 3 ?x)) '(((s 3 3)))))
    (ok (eq t (holds-p program '(s 3 3))))))

(deftest a-fact-variable-takes-no-symbol-through-a-repeated-query-variable
  (let ((program (stand-in-program :facts '((u ?a foo)))))
    (ok (null (answers program '(u ?x ?x))))
    (ok (null (holds-p program '(u foo foo))))
    (ok (equal (answers program '(u ?x ?y)) '(((u ?x foo))))))
  (let ((program (stand-in-program :facts '((u foo ?a)))))
    (ok (null (answers program '(u ?x ?x))))
    (ok (equal (answers program '(u ?x ?y)) '(((u foo ?y)))))))

(deftest a-constrained-fact-variable-takes-no-symbol-through-a-repeated-query-variable
  (let ((program (stand-in-program :facts '((:constrained (p ?a ?c bar) (>= ?a 0))))))
    (ok (null (answers program '(p ?y ?x ?x))))
    (ok (null (holds-p program '(p 1 bar bar))))
    (ok (equal (answers program '(p ?y ?x ?z)) '(((p ?y ?x bar) (>= ?y 0)))))
    ;; two variables of the fact through one of the query are one number
    (ok (equal (answers program '(p ?x ?x bar)) '(((p ?x ?x bar) (>= ?x 0)))))))

(defun instance-of-pattern-p (pattern atom)
  "Is the ground ATOM an instance of the query PATTERN, a variable standing for any constant?"
  (let ((bindings '()))
    (and (eq (first pattern) (first atom))
         (= (length pattern) (length atom))
         (every (lambda (term value)
                  (if (lp:logic-variable-p term)
                      (let ((binding (assoc term bindings)))
                        (cond (binding (equal (cdr binding) value))
                              (t (push (cons term value) bindings) t)))
                      (equal term value)))
                (rest pattern) (rest atom)))))

(defun ground-points (arity domain)
  (if (zerop arity)
      '(())
      (loop for rest in (ground-points (1- arity) domain)
            append (loop for constant in domain collect (cons constant rest)))))

(deftest query-agrees-with-holds-p-on-ground-points
  ;; generated models and patterns over symbols and numbers: a ground atom is in an answer exactly when it is
  ;; an instance of the pattern and holds
  (let ((random (review-random 20261225))
        (domain '(foo bar 0 1 2))
        (points 0)
        (mismatches '()))
    (flet ((pick (list) (nth (funcall random (length list)) list)))
      (dotimes (i 60)
        (let* ((arity (+ 2 (funcall random 2)))
               (facts (loop repeat (+ 1 (funcall random 2))
                            collect (let* ((args (loop repeat arity collect (pick '(?a ?b ?a foo 1))))
                                           (variables (remove-if-not #'lp:logic-variable-p args)))
                                      (if (and variables (zerop (funcall random 2)))
                                          `(:constrained (r ,@args) (>= ,(first variables) 1))
                                          `(r ,@args)))))
               (pattern `(r ,@(loop repeat arity collect (pick '(?x ?y ?x foo bar 1 2)))))
               (program (stand-in-program :facts facts))
               (store (program-store program))
               (answers (query program pattern)))
          (dolist (args (ground-points arity domain))
            (let* ((atom (cons 'r args))
                   (expected (and (instance-of-pattern-p pattern atom) (holds-p program atom) t))
                   (got (and (some (lambda (answer) (values (fact-covers-p answer (fact atom) :store store)))
                                   answers)
                             t)))
              (incf points)
              (unless (eq expected got)
                (push (list facts pattern atom) mismatches)))))))
    (ok (> points 1000))
    (ok (null mismatches)
        (format nil "~D of ~D ground points differ~@[, the first: ~S~]"
                (length mismatches) points (first (last mismatches))))))

;;; D2: an expression that is not a proper list

(deftest-parametrize a-dotted-expression-in-a-rule-is-malformed
    ((form)
     :rows '(((rule (p ?x) :- (q ?x) (:where (<= (+ ?x . 1) 2))))
             ((rule (p ?x) :- (q ?x) (:where (<= ?x (+ 1 (* 2 . ?x))))))
             ((rule (p ?x) :- (q ?x) (:where (>= ?x (- . 1)))))
             ((rule (p ?x) :- (q ?x) (:where (= (+ ?x 1 . foo) 0))))
             ((rule (p ?x) :- (q ?x) (:where (<= ?x 5) (<= (+ ?x . 1) 2))))))
  (ok (refused :malformed form (parse-rule form))))

(deftest a-dotted-expression-in-a-fact-or-a-query-is-malformed
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((q 1) (:constrained (v ?x) (>= ?x 0)))))
         (before (program-state program))
         (dotted '((<= (+ ?x . 1) 2)))
         (fact-form '(:constrained (q ?x) (<= (+ ?x . 1) 2))))
    (ok (refused :malformed fact-form (stand-in-program :facts (list fact-form))))
    (ok (refused :malformed dotted (assert-fact program '(q ?x) :where dotted)))
    (ok (refused :malformed dotted (retract-fact program '(v ?x) :where dotted)))
    (ok (refused :malformed dotted (query program '(v ?x) :where dotted)))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))
    (ok (refused :malformed dotted (canonical-fact '(q ?x) dotted :store (exact-store))))
    (ok (refused :malformed '(+ ?x . 1) (fact-bounds (fact '(q ?x) '(>= ?x 0)) '(+ ?x . 1) :store (exact-store))))
    (ok (refused :malformed dotted (fact-bounds (fact '(q ?x) (first dotted)) '?x :store (exact-store))))))

(defparameter *review-junk*
  (list 5 "s" nil :where :- 'not '?x 1.5 #c(1 2) '(:where) '(a . b) '(p . q) '(<= ?x . 1) '(+ ?x . 2)
        '(< ?x 1) '(* ?x ?x) '(:where (<= ?x 1) . 3) '(q (f ?x)) '(= ?x foo))
  "What MUTATED puts in the place of a part of a form.")

(defun mutated (form random)
  "FORM with one of its parts, the CAR or the CDR of one of its conses, replaced by a piece of *REVIEW-JUNK*."
  (let ((slots 0)
        (index -1))
    (labels ((count-slots (x)
               (when (consp x)
                 (incf slots 2)
                 (count-slots (car x))
                 (count-slots (cdr x)))))
      (count-slots form))
    (let ((target (funcall random slots)))
      (labels ((walk (x)
                 (if (consp x)
                     (let* ((head (slot (car x)))
                            (tail (slot (cdr x))))
                       (cons head tail))
                     x))
               (slot (x)
                 (if (= (incf index) target)
                     (nth (funcall random (length *review-junk*)) *review-junk*)
                     (walk x))))
        (walk form)))))

(deftest malformed-input-is-refused-with-this-protocols-conditions
  ;; whatever part of a form is replaced, the functions that read forms return or signal a
  ;; CONSTRAINT-LOGIC-ERROR: never a TYPE-ERROR, never a condition of the protocols below
  (let* ((random (review-random 7))
         (rules '((rule (fits ?p ?s ?w) :- (min-width ?p ?lo) (slot-width ?s ?hi) (:where (<= ?lo ?w) (<= ?w ?hi)))
                  (rule (p ?x ?y) :- (q ?x) (not (r ?x)) (:where (= ?y (+ (* 2 ?x) 1))) (>= ?x 0))
                  (rule (p ?x) :- (:where (>= ?x 5) (<= (- ?x 1) 10)))))
         (where '((<= (+ ?x 1) 2) (>= (* 2 ?x) (- ?y))))
         (program (stand-in-program :facts '((q 1) (:constrained (v ?x ?y) (>= ?x 0) (<= ?x ?y)))))
         (bounded (fact '(v ?x ?y) '(>= ?x 0) '(<= ?x ?y) '(<= ?y 9)))
         (store (exact-store))
         (calls 0)
         (leaks '()))
    (flet ((try (label thunk)
             (incf calls)
             (handler-case (setf *sink* (funcall thunk))
               (constraint-logic-error () nil)
               (error (c) (push (list label (type-of c)) leaks)))))
      (dotimes (i 1000)
        (let ((rule (mutated (nth (funcall random (length rules)) rules) random))
              (atom (mutated '(v ?x ?y) random))
              (constraints (mutated where random))
              (expression (mutated '(+ (* 2 ?x) (- ?y) 1) random)))
          (try (list 'parse-rule rule) (lambda () (parse-rule rule)))
          (try (list 'make-program rule) (lambda () (stand-in-program :rules (list rule))))
          (try (list 'make-program atom constraints)
               (lambda () (stand-in-program :facts (list (list* :constrained atom constraints)))))
          (try (list 'query atom constraints) (lambda () (query program atom :where constraints)))
          (try (list 'query-where constraints) (lambda () (query program '(v ?x ?y) :where constraints)))
          (try (list 'holds-p atom) (lambda () (holds-p program atom)))
          (try (list 'assert-fact atom constraints)
               (lambda ()
                 (assert-fact program atom :where constraints)
                 (retract-fact program atom :where constraints)))
          (try (list 'retract-fact atom constraints) (lambda () (retract-fact program atom :where constraints)))
          (try (list 'canonical-fact atom constraints)
               (lambda () (canonical-fact atom constraints :store store)))
          (try (list 'canonical-fact constraints)
               (lambda () (canonical-fact '(v ?x ?y) constraints :store store)))
          (try (list 'fact-bounds expression) (lambda () (fact-bounds bounded expression :store store))))))
    (ok (= calls 11000))
    (ok (null leaks)
        (format nil "~D of ~D calls leaked~@[, the first: ~S~]" (length leaks) calls (first (last leaks))))))

;;; S1: :where literals need the :- before them

(deftest-parametrize where-literals-without-the-arrow-are-malformed
    ((form)
     :rows '(((rule (p ?x) (:where (>= ?x 0))))
             ((rule (p ?x) (:where (>= ?x 0)) (:where (<= ?x 5))))
             ((rule (p ?x) (:where (>= ?x 0)) :- (q ?x)))
             ((rule (p ?x) (:where)))))
  (ok (refused :malformed form (parse-rule form))))

;;; S2: a sample of a fact without constraints

(deftest fact-sample-without-constraints-asks-no-store
  ;; there is no optimize backend here
  (let ((op:*optimize-backend* nil) (*constraint-store* nil))
    (ok (equal (multiple-value-list (fact-sample (fact '(p ?x b ?y ?x)))) '((p 0 b 0 0) :sample)))
    (ok (equal (multiple-value-list (fact-sample (fact '(p ?x)) :store (make-store))) '((p 0) :sample))))
  (let ((store (make-counting-store)))
    (ok (equal (multiple-value-list (fact-sample (fact '(p ?x ?y)) :store store)) '((p 0 0) :sample)))
    (ok (zerop (counting-store-calls store)))))

;;; :where is a reserved relation name

(deftest-parametrize a-rule-over-the-relation-where-is-malformed
    ((form)
     :rows '(((rule (:where 1) :- (q ?x)))
             ((rule (:where) :- (q ?x)))
             ((rule (:where ?x) :- (q ?x)))
             ((rule (:where ?x) :- (q ?x) (:where (>= ?x 0))))
             ((rule (p ?x) :- (q ?x) (not (:where ?x))))
             ((rule (:where 1)))))
  (ok (refused :malformed form (parse-rule form))))

(deftest a-fact-a-pattern-or-an-atom-over-the-relation-where-is-malformed
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((q 1))))
         (before (program-state program)))
    (dolist (form (list '(:where 1) '(:where) '(:where ?x) '(:constrained (:where ?x) (>= ?x 0)) (fact '(:where 1))))
      (ok (refused :malformed form (stand-in-program :facts (list form)))))
    (ok (refused :malformed '(:where 1) (assert-fact program '(:where 1))))
    (ok (refused :malformed '(:where ?x) (assert-fact program '(:where ?x) :where '((>= ?x 0)))))
    (ok (refused :malformed '(:where 1) (retract-fact program '(:where 1))))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))
    (ok (refused :malformed '(:where ?x) (query program '(:where ?x))))
    (ok (refused :malformed '(:where 1) (holds-p program '(:where 1))))
    (ok (refused :malformed '(:where 1) (explain program '(:where 1))))
    (ok (refused :malformed '(:where 1) (why-not program '(:where 1))))))

;;; Numbers that are not finite reals

(defun non-finite-numbers ()
  "Numbers that are not finite reals: complex numbers, and where the implementation names them the float
infinities and a NaN."
  (append (list #c(1 2) #c(1.5 2.5))
          #+sbcl (let ((infinity (symbol-value 'sb-ext:double-float-positive-infinity)))
                   (list infinity
                         (symbol-value 'sb-ext:single-float-negative-infinity)
                         (sb-int:with-float-traps-masked (:invalid)
                           (- infinity infinity))))))

(deftest a-number-that-is-not-a-finite-real-is-non-linear-in-a-rule
  (dolist (number (non-finite-numbers))
    (dolist (constraint (list `(<= ?x ,number)
                              `(>= ,number ?x)
                              `(= ?x (+ 1 ,number))))
      (ok (refused :non-linear constraint (parse-rule `(rule (p ?x) :- (q ?x) (:where ,constraint))))
          (format nil "~S in a rule" constraint)))))

(deftest a-number-that-is-not-a-finite-real-is-non-linear-in-facts-and-queries
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((:constrained (v ?x) (>= ?x 0)))))
         (before (program-state program)))
    (dolist (number (non-finite-numbers))
      (let ((constraint `(<= ?x ,number)))
        (ok (refused :non-linear constraint (stand-in-program :facts `((:constrained (v ?x) ,constraint)))))
        (ok (refused :non-linear constraint (assert-fact program '(v ?x) :where (list constraint))))
        (ok (refused :non-linear constraint (retract-fact program '(v ?x) :where (list constraint))))
        (ok (refused :non-linear constraint (query program '(v ?x) :where (list constraint))))
        (ok (refused :non-linear constraint (canonical-fact '(v ?x) (list constraint) :store (exact-store))))
        (ok (refused :non-linear `(+ ?x ,number)
              (fact-bounds (fact '(v ?x) '(>= ?x 0)) `(+ ?x ,number) :store (exact-store))))))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))))

;;; The form of :malformed for a :where argument

(deftest-parametrize a-malformed-where-argument-is-the-form-of-the-condition
    ((where)
     :rows '((((<= ?x 1) . 2))
             (5)
             (((between ?x 1 2)))
             (((<= ?x 1) (<= ?x)))
             ((<= ?x 1))))
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((:constrained (v ?x) (>= ?x 0)))))
         (before (program-state program)))
    (ok (refused :malformed where (query program '(v ?x) :where where)))
    (ok (refused :malformed where (assert-fact program '(v ?x) :where where)))
    (ok (refused :malformed where (retract-fact program '(v ?x) :where where)))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))))

(deftest a-malformed-atom-or-pattern-is-still-the-form-of-the-condition
  (let ((program (stand-in-program :facts '((q 1)))))
    (ok (refused :malformed '(v (f 1)) (query program '(v (f 1)) :where '((<= ?x 1) . 2))))
    (ok (refused :malformed '(v (f 1)) (assert-fact program '(v (f 1)) :where 5)))
    (ok (refused :malformed '(:constrained (v ?x) (between ?x 1 2))
          (stand-in-program :facts '((:constrained (v ?x) (between ?x 1 2))))))))

;;; CANONICAL-FACT and FACT-BOUNDS check their input

(deftest canonical-fact-checks-its-constraints
  (flet ((canonical-of (constraints) (canonical-fact '(p ?x ?y) constraints :store (exact-store))))
    (ok (refused :strict-inequality '(< ?x 1) (canonical-of '((< ?x 1)))))
    (ok (refused :strict-inequality '(/= ?x ?y) (canonical-of '((>= ?x 0) (/= ?x ?y)))))
    (ok (refused :non-linear '(<= (* ?x ?y) 1) (canonical-of '((<= (* ?x ?y) 1)))))
    (ok (refused :non-linear '(<= ?x (foo 1)) (canonical-of '((<= ?x (foo 1))))))
    (ok (refused :malformed '((<= ?x 1) . 2) (canonical-of '((<= ?x 1) . 2))))
    (ok (refused :malformed '((between ?x 1 2)) (canonical-of '((between ?x 1 2)))))
    (ok (refused :malformed 5 (canonical-of 5)))
    ;; a constant that is not a number is not a defect of the form: the constraints cannot hold
    (ok (equal (multiple-value-list (canonical-of '((<= ?x foo)))) '(nil :infeasible)))))

(deftest fact-bounds-checks-its-expression
  (let ((f (fact '(p ?x ?y) '(>= ?x 0) '(<= ?x ?y) '(<= ?y 9))))
    (flet ((bounds-of (expression) (fact-bounds f expression :store (exact-store))))
      (ok (refused :non-linear '(+ ?x foo) (bounds-of '(+ ?x foo))))
      (ok (refused :non-linear '(* ?x ?y) (bounds-of '(* ?x ?y))))
      (ok (refused :non-linear '(foo ?x) (bounds-of '(foo ?x))))
      (ok (refused :non-linear "wide" (bounds-of "wide")))
      (ok (refused :non-linear :k (bounds-of :k)))
      ;; a variable the fact does not have
      (ok (refused :non-linear '(+ ?x ?z) (bounds-of '(+ ?x ?z))))
      (ok (refused :non-linear '?z (bounds-of '?z)))
      (ok (equal (multiple-value-list (bounds-of '(- ?y ?x))) '(0 9 :bounds))))))

(deftest fact-bounds-checks-the-constraints-of-its-fact
  (flet ((bounds-of (&rest constraints)
           (fact-bounds (apply #'fact '(p ?x) constraints) '?x :store (exact-store))))
    (ok (refused :strict-inequality '(< ?x 1) (bounds-of '(< ?x 1))))
    (ok (refused :non-linear '(<= (* ?x ?x) 1) (bounds-of '(>= ?x 0) '(<= (* ?x ?x) 1))))
    (ok (refused :malformed '((between ?x 1 2)) (bounds-of '(between ?x 1 2))))
    ;; a fact that cannot hold has no bounds, also when a constant that is not a number says so
    (ok (equal (multiple-value-list (bounds-of '(>= ?x 3) '(<= ?x 2))) '(nil nil :infeasible)))
    (ok (equal (multiple-value-list (bounds-of '(>= ?x foo))) '(nil nil :infeasible)))))

;;; FACT-SAMPLE of a fact that cannot hold

(deftest fact-sample-of-a-fact-that-cannot-hold
  (ok (equal (multiple-value-list (fact-sample (fact '(p ?x) '(>= ?x 3) '(<= ?x 2)) :store (exact-store)))
             '(nil :infeasible)))
  (ok (equal (multiple-value-list (fact-sample (fact '(p ?x ?y) '(<= (+ ?x 1) ?y) '(<= ?y ?x)) :store (exact-store)))
             '(nil :infeasible)))
  ;; a constant that is not a number where a number is needed
  (ok (equal (multiple-value-list (fact-sample (fact '(p ?x) '(>= ?x foo)) :store (exact-store)))
             '(nil :infeasible))))

(deftest fact-sample-checks-the-constraints-of-its-fact
  (flet ((sample-of (&rest constraints)
           (fact-sample (apply #'fact '(p ?x) constraints) :store (exact-store))))
    (ok (refused :strict-inequality '(< ?x 1) (sample-of '(< ?x 1))))
    (ok (refused :non-linear '(<= (* ?x ?x) 1) (sample-of '(<= (* ?x ?x) 1))))
    (ok (refused :malformed '((between ?x 1 2)) (sample-of '(between ?x 1 2))))))

;;; Undecided reads

(defun undecided-program (backend store)
  "A program whose model has a fact that needs the store, one that covers without it, and a ground one."
  (stand-in-program :backend backend :store store
                    :facts '((:constrained (w ?x ?y) (<= ?x ?y) (>= ?x 0))
                             (w ?a 7)
                             (n 1))))

(deftest holds-p-says-whether-it-was-decided
  (let* ((store (make-counting-store))
         (program (undecided-program (stand-in) store)))
    (ok (equal (multiple-value-list (holds-p program '(w 3 4))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(w 5 4))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(n 2))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(unknown 2))) '(nil t)))
    ;; from here on the store decides nothing
    (setf (counting-store-budget store) 0)
    (multiple-value-bind (values signals) (call-recording-budgets (lambda () (holds-p program '(w 3 4))))
      (ok (equal values '(nil nil)))
      (ok (only-store-signals-p signals 0)))
    (multiple-value-bind (values signals) (call-recording-budgets (lambda () (holds-p program '(w 5 4))))
      (ok (equal values '(nil nil)))
      (ok (only-store-signals-p signals 0)))
    ;; STORE-VALUE asks again, and the answer is decided
    (ok (equal (call-recording-budgets (lambda () (holds-p program '(w 3 4))) 1000) '(t t)))
    (ok (equal (call-recording-budgets (lambda () (holds-p program '(w 5 4))) 1000) '(nil t)))
    ;; what needs no store is decided
    (ok (equal (multiple-value-list (holds-p program '(n 1))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(n 2))) '(nil t)))
    ;; a fact that covers decides, whatever the store left open about another
    (ok (equal (multiple-value-list (holds-p program '(w 3 7))) '(t t)))))

(deftest explain-says-whether-it-was-decided
  (let* ((store (make-counting-store))
         (backend (stand-in))
         (program (undecided-program backend store)))
    (multiple-value-bind (proof decided-p) (explain program '(w 3 4))
      (ok (typep proof 'proof))
      (ok (eq decided-p t)))
    (multiple-value-bind (answer decided-p) (explain program '(w 5 4))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))
    ;; a constrained fact that no fact of the model covers
    (ok (equal (multiple-value-list (explain program (fact '(w ?x ?y) '(<= ?x ?y)))) '(nil t)))
    (let ((explained (length (stand-in-explained backend)))
          (asked (length (stand-in-asked-why-not backend))))
      (setf (counting-store-budget store) 0)
      (dolist (question (list '(w 3 4) '(w 5 4) (fact '(w ?x ?y) '(<= ?x ?y) '(>= ?x 1))))
        (multiple-value-bind (values signals) (call-recording-budgets (lambda () (explain program question)))
          (ok (equal values '(nil nil)))
          (ok (only-store-signals-p signals 0))))
      ;; the backend was asked for nothing: neither a proof nor a why-not is built on a guess
      (ok (= explained (length (stand-in-explained backend))))
      (ok (= asked (length (stand-in-asked-why-not backend)))))
    (let ((values (call-recording-budgets (lambda () (explain program '(w 3 4))) 1000)))
      (ok (typep (first values) 'proof))
      (ok (eq (second values) t)))
    (let ((values (call-recording-budgets (lambda () (explain program '(w 5 4))) 1000)))
      (ok (typep (first values) 'why-not))
      (ok (eq (second values) t)))))

(deftest why-not-says-whether-it-was-decided
  (let* ((store (make-counting-store))
         (backend (stand-in))
         (program (undecided-program backend store)))
    (ok (equal (multiple-value-list (why-not program '(w 3 4))) '(nil t)))
    (multiple-value-bind (answer decided-p) (why-not program '(w 5 4))
      (ok (typep answer 'why-not))
      (ok (eq decided-p t)))
    (let ((asked (length (stand-in-asked-why-not backend))))
      (setf (counting-store-budget store) 0)
      (dolist (atom '((w 3 4) (w 5 4)))
        (multiple-value-bind (values signals) (call-recording-budgets (lambda () (why-not program atom)))
          (ok (equal values '(nil nil)))
          (ok (only-store-signals-p signals 0))))
      (ok (= asked (length (stand-in-asked-why-not backend)))))
    (ok (equal (call-recording-budgets (lambda () (why-not program '(w 3 4))) 1000) '(nil t)))
    (let ((values (call-recording-budgets (lambda () (why-not program '(w 5 4))) 1000)))
      (ok (typep (first values) 'why-not))
      (ok (eq (second values) t)))
    ;; what needs no store is decided
    (ok (equal (multiple-value-list (why-not program '(n 1))) '(nil t)))
    (ok (equal (multiple-value-list (why-not program '(w 3 7))) '(nil t)))))

;;; An undecided base fact

(defun undecided-condition (thunk)
  "The CONSTRAINT-LOGIC-UNDECIDED THUNK signals, or NIL when it returns."
  (handler-case (progn (setf *sink* (funcall thunk)) nil)
    (constraint-logic-undecided (c) c)))

(deftest the-undecided-condition
  (ok (subtypep 'constraint-logic-undecided 'constraint-logic-error))
  (ng (subtypep 'constraint-logic-undecided 'constraint-logic-syntax-error))
  (let ((c (make-condition 'constraint-logic-undecided :form '(w ?x) :budget 12)))
    (ok (equal (constraint-logic-undecided-form c) '(w ?x)))
    (ok (eql (constraint-logic-undecided-budget c) 12))
    (let ((text (let ((*print-pretty* nil)) (princ-to-string c))))
      (ok (search "(W ?X)" text))
      (ok (search "12" text)))))

(deftest a-write-with-an-undecided-base-fact-signals-and-changes-nothing
  (let* ((store (make-counting-store))
         (backend (stand-in))
         (program (stand-in-program :backend backend :store store
                                    :facts '((m 1) (:constrained (v ?x) (>= ?x 0)))))
         (before (program-state program)))
    (setf (counting-store-budget store) 0)
    (let ((c (undecided-condition (lambda () (assert-fact program '(w ?x) :where '((>= ?x 0)))))))
      (ok (typep c 'constraint-logic-undecided))
      (ok (equal (constraint-logic-undecided-form c) '(w ?x)))
      (ok (eql (constraint-logic-undecided-budget c) 0)))
    (let ((c (undecided-condition (lambda () (retract-fact program '(v ?x) :where '((>= ?x 0)))))))
      (ok (typep c 'constraint-logic-undecided))
      (ok (equal (constraint-logic-undecided-form c) '(v ?x)))
      (ok (eql (constraint-logic-undecided-budget c) 0)))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))
    ;; the :store condition comes first, and STORE-VALUE on it still resumes the write
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (assert-fact program '(w ?x) :where '((>= ?x 0)))) 1000)
      (ok (eq (first values) program))
      (ok (only-store-signals-p signals 0)))
    (ok (= 2 (evaluations backend)))
    (ok (equal (fact-forms (program-base-facts program))
               '(((m 1)) ((v ?x) (>= ?x 0)) ((w ?x) (>= ?x 0)))))
    ;; a fact that needs no store is written whatever the budget
    (assert-fact program '(m 2))
    (ok (= 3 (evaluations backend)))))

(deftest make-program-with-an-undecided-base-fact-signals
  (let* ((backend (stand-in))
         (form '(:constrained (w ?x) (>= ?x 0)))
         (c (undecided-condition (lambda ()
                                   (stand-in-program :backend backend :store (exact-store 0)
                                                     :facts (list '(m 1) form))))))
    (ok (typep c 'constraint-logic-undecided))
    (ok (equal (constraint-logic-undecided-form c) form))
    (ok (eql (constraint-logic-undecided-budget c) 0))
    (ok (zerop (evaluations backend)))))

;;; The default store budget

(deftest the-default-store-budget
  (ok (eql *store-budget* 1000))
  (ok (eql (store-budget (make-store)) 1000))
  (let ((text (documentation '*store-budget* 'variable)))
    (ok (search "optimize-protocol" text))
    (ok (search "projection" text))))

;;; D4: docstrings

(deftest every-exported-function-has-a-docstring
  (let ((missing '())
        (functions 0))
    (do-external-symbols (symbol '#:constraint-logic-protocol)
      (when (fboundp symbol)
        (incf functions)
        (unless (documentation symbol 'function)
          (push symbol missing))))
    (ok (> functions 60))
    (ok (null missing)
        (format nil "~D of ~D exported functions have no docstring~@[: ~(~{~A~^ ~}~)~]"
                (length missing) functions (sort missing #'string<)))))
