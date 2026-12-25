(in-package #:constraint-logic-protocol/tests)

;;; Terms and rules: PARSE-RULE, the readers, safety, what is refused.

(defparameter *fits-rule*
  '(rule (fits ?panel ?slot ?w) :-
    (min-width ?panel ?lo) (slot-width ?slot ?hi)
    (:where (<= ?lo ?w) (<= ?w ?hi))))

(deftest parse-rule-readers
  (let ((rule (parse-rule *fits-rule*)))
    (ok (typep rule 'rule))
    (ok (equal (rule-form rule) *fits-rule*))
    (ok (equal (rule-head rule) '(fits ?panel ?slot ?w)))
    (ok (equal (rule-body rule) '((min-width ?panel ?lo) (slot-width ?slot ?hi))))
    (ok (equal (rule-constraints rule) '((<= ?lo ?w) (<= ?w ?hi))))
    (ok (equal (rule-variables rule) '(?panel ?slot ?w ?lo ?hi)))))

(deftest parse-rule-returns-a-rule-as-it-is
  (let ((rule (parse-rule *fits-rule*)))
    (ok (eq (parse-rule rule) rule))))

(deftest several-where-literals-anywhere
  ;; the constraints of all :where literals are conjoined in order; the body is the rest, in order
  (let ((rule (parse-rule '(rule (p ?x) :-
                            (:where (>= ?x 0))
                            (q ?y)
                            (:where (<= ?x ?y) (<= ?y 9))
                            (not (r ?y))
                            (< ?y 5)))))
    (ok (equal (rule-body rule) '((q ?y) (not (r ?y)) (< ?y 5))))
    (ok (equal (rule-constraints rule) '((>= ?x 0) (<= ?x ?y) (<= ?y 9))))
    (ok (equal (rule-variables rule) '(?x ?y)))))

(deftest rule-without-where
  (let ((rule (parse-rule '(rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z)))))
    (ok (equal (rule-head rule) '(path ?x ?z)))
    (ok (equal (rule-body rule) '((path ?x ?y) (edge ?y ?z))))
    (ok (null (rule-constraints rule)))
    (ok (equal (rule-variables rule) '(?x ?z ?y)))))

(deftest rule-with-where-only
  ;; no positive body atom: ?x is a constraint variable
  (let ((rule (parse-rule '(rule (p ?x) :- (:where (>= ?x 5))))))
    (ok (null (rule-body rule)))
    (ok (equal (rule-constraints rule) '((>= ?x 5))))
    (ok (equal (rule-variables rule) '(?x)))))

(deftest an-empty-where-adds-nothing
  (let ((rule (parse-rule '(rule (p ?x) :- (q ?x) (:where)))))
    (ok (equal (rule-body rule) '((q ?x))))
    (ok (null (rule-constraints rule)))))

(deftest floats-are-read-exactly
  (let ((rule (parse-rule '(rule (p ?x 1.5) :- (q ?x 0.25) (:where (<= ?x 0.5) (>= (* 0.75 ?x) -2.0))))))
    (ok (equal (rule-head rule) '(p ?x 3/2)))
    (ok (equal (rule-body rule) '((q ?x 1/4))))
    (ok (equal (rule-constraints rule) '((<= ?x 1/2) (>= (* 3/4 ?x) -2))))))

(deftest constraints-keep-their-expressions
  ;; a constraint is kept as written: nothing is folded or reordered by the reader
  (let ((rule (parse-rule '(rule (side-by-side ?a ?b ?window) :-
                            (fits ?a ?s1 ?wa) (fits ?b ?s2 ?wb) (window-width ?window ?total)
                            (:where (<= (+ ?wa ?wb 8) ?total) (= (- ?total (/ ?wa 2)) (* 3 (+ ?wb 1))))))))
    (ok (equal (rule-constraints rule)
               '((<= (+ ?wa ?wb 8) ?total) (= (- ?total (/ ?wa 2)) (* 3 (+ ?wb 1))))))
    (ok (equal (rule-variables rule) '(?a ?b ?window ?s1 ?wa ?s2 ?wb ?total)))))

(deftest built-ins-are-body-literals
  ;; outside :where the six comparisons are logic-protocol's built-ins, strict ones included
  (let ((rule (parse-rule '(rule (p ?x ?y) :- (q ?x) (q ?y) (< ?x ?y) (/= ?x 3) (= ?y 4) (>= ?x 0) (> ?y 0) (<= ?x 9)))))
    (ok (equal (rule-body rule)
               '((q ?x) (q ?y) (< ?x ?y) (/= ?x 3) (= ?y 4) (>= ?x 0) (> ?y 0) (<= ?x 9))))
    (ok (null (rule-constraints rule)))))

;;; Safety

(deftest a-head-variable-in-a-constraint-only-is-safe
  (ok (typep (parse-rule '(rule (p ?x) :- (q ?a) (:where (>= ?x ?a)))) 'rule))
  ;; a variable that is in constraints only, and not in the head, is safe too
  (ok (typep (parse-rule '(rule (possible) :- (:where (>= ?x 0) (<= ?x 1)))) 'rule)))

(deftest-parametrize unsafe-rules
    ((form)
     :rows '(;; a head variable in no positive body atom and no constraint
             ((rule (p ?x ?y) :- (q ?x)))
             ((rule (p ?x ?y) :- (q ?x) (:where (>= ?x 0))))
             ((rule (p ?x) :-))
             ;; a head variable in a negated atom or a built-in only
             ((rule (p ?x ?y) :- (q ?x) (not (r ?y))))
             ;; a variable of a negated atom must be in a positive body atom: a constraint does not do
             ((rule (p ?x) :- (q ?x) (not (r ?y))))
             ((rule (p ?x) :- (q ?x) (not (r ?y)) (:where (>= ?y 0))))
             ((rule (p ?x) :- (not (r ?x)) (:where (>= ?x 0))))
             ;; so must a variable of a built-in
             ((rule (p ?x) :- (q ?x) (< ?y 3)))
             ((rule (p ?x) :- (q ?x) (< ?x ?y) (:where (>= ?y 0))))
             ((rule (p ?x) :- (= ?x 3) (:where (>= ?x 0))))))
  (multiple-value-bind (reason error-form) (syntax-reason (parse-rule form))
    (ok (eq reason :unsafe))
    (ok (equal error-form form))))

;;; Malformed

(deftest-parametrize malformed-rules
    ((form)
     :rows '((42)
             ("rule")
             ((rule))
             ((not-a-rule (p ?x) :- (q ?x)))
             ((rule (p ?x) (q ?x)))
             ((rule ("p" ?x) :- (q ?x)))
             ((rule (p ?x) :- (q ?x) 5))
             ((rule (p ?x) :- (q (f ?x))))
             ;; a :where whose content is not a relation of exactly two expressions
             ((rule (p ?x) :- (q ?x) (:where 5)))
             ((rule (p ?x) :- (q ?x) (:where ?x)))
             ((rule (p ?x) :- (q ?x) (:where (<= ?x))))
             ((rule (p ?x) :- (q ?x) (:where (<= ?x 1 2))))
             ((rule (p ?x) :- (q ?x) (:where (between ?x 1 2))))
             ((rule (p ?x) :- (q ?x) (:where (q ?x))))))
  (multiple-value-bind (reason error-form) (syntax-reason (parse-rule form))
    (ok (eq reason :malformed))
    (ok (equal error-form form))))

(deftest-parametrize non-linear-constraints
    ((constraint)
     :rows '(((<= (* ?x ?y) 1))
             ((= ?x (/ 1 ?y)))
             ((>= (* ?x ?x) 0))
             ((<= (square ?x) 4))
             ((<= (/ ?x 0) 4))))
  (multiple-value-bind (reason error-form)
      (syntax-reason (parse-rule `(rule (p ?x ?y) :- (q ?x ?y) (:where ,constraint))))
    (ok (eq reason :non-linear))
    (ok (equal error-form constraint))))

(deftest linear-expressions-are-accepted
  (let ((rule (parse-rule '(rule (p ?x ?y) :- (q ?x ?y)
                            (:where (<= (* 2 (+ 1 1) ?x) (- ?y)) (= (/ ?x 4) (+)) (>= (* 3 ?x 2) (- ?y ?x 1)))))))
    (ok (= 3 (length (rule-constraints rule))))))

;;; Refused as unsupported

(deftest-parametrize strict-inequalities-in-where
    ((constraint)
     :rows '(((< ?x 1))
             ((> ?x 1))
             ((/= ?x 1))
             ((< (+ ?x 1) (* 2 ?x)))))
  (multiple-value-bind (feature error-form)
      (unsupported-feature (parse-rule `(rule (p ?x) :- (q ?x) (:where (>= ?x 0) ,constraint))))
    (ok (eq feature :strict-inequality))
    (ok (equal error-form constraint))))

(deftest-parametrize string-built-ins
    ((literal)
     :rows '(((glob "a*" ?s))
             ((prefix "ab" ?s))))
  (multiple-value-bind (feature error-form)
      (unsupported-feature (parse-rule `(rule (p ?s) :- (name ?s) ,literal)))
    (ok (eq feature :string-builtins))
    (ok (equal error-form literal))))

(deftest aggregates-are-refused
  (multiple-value-bind (feature error-form)
      (unsupported-feature (parse-rule '(rule (least ?p ?t) :- (panel ?p) (aggregate :min ?t ?d (delay ?p ?d)))))
    (ok (eq feature :aggregates))
    (ok (equal error-form '(aggregate :min ?t ?d (delay ?p ?d))))))

(deftest other-rule-kinds-are-refused
  (let ((form '(rule (next (state ?s2)) :- (state ?s1) (step ?s1 ?s2))))
    (multiple-value-bind (feature error-form) (unsupported-feature (parse-rule form))
      (ok (eq feature :rule-kind))
      (ok (equal error-form form)))))

(deftest refusals-are-constraint-logic-errors
  (ok (signals (setf *sink* (parse-rule '(rule (p ?x ?y) :- (q ?x)))) 'constraint-logic-error))
  (ok (signals (setf *sink* (parse-rule '(rule (p ?x) :- (q ?x) (:where (< ?x 1))))) 'constraint-logic-error))
  (ok (signals (setf *sink* (parse-rule 42)) 'constraint-logic-syntax-error))
  (ok (signals (setf *sink* (parse-rule '(rule (p ?s) :- (name ?s) (glob "a*" ?s))))
               'constraint-logic-unsupported)))
