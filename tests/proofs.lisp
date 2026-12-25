(in-package #:constraint-logic-protocol/tests)

;;; Proofs, why-nots and reasons are data: constructors, readers and the two summaries.

(deftest make-proof-and-its-readers
  (let* ((rule (parse-rule (first *panel-rules*)))
         (lo (make-proof :fact (fact '(min-width nav 200))))
         (hi (make-proof :fact (fact '(slot-width left 320))))
         (f (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320)))
         (proof (make-proof :fact f :rule rule :premises (list lo hi)
                            :bindings '((?panel . nav) (?slot . left) (?lo . 200) (?hi . 320))
                            :constraints '((<= 200 ?w) (<= ?w 320))
                            :negated '((closed left)) :builtins '((/= nav left)))))
    (ok (typep proof 'proof))
    (ok (eq (proof-fact proof) f))
    (ok (eq (proof-rule proof) rule))
    (ok (equal (proof-premises proof) (list lo hi)))
    (ok (equal (proof-bindings proof) '((?panel . nav) (?slot . left) (?lo . 200) (?hi . 320))))
    (ok (equal (proof-constraints proof) '((<= 200 ?w) (<= ?w 320))))
    (ok (equal (proof-negated proof) '((closed left))))
    (ok (equal (proof-builtins proof) '((/= nav left))))))

(deftest a-proof-of-a-base-fact
  (let ((proof (make-proof :fact (fact '(p ?x) '(>= ?x 0)) :constraints '((>= ?x 0)))))
    (ok (null (proof-rule proof)))
    (ok (null (proof-premises proof)))
    (ok (null (proof-bindings proof)))
    (ok (null (proof-negated proof)))
    (ok (null (proof-builtins proof)))
    (ok (equal (proof-constraints proof) '((>= ?x 0))))))

(defun sample-proof ()
  "A proof of (path 1 3) over two edges, with the rules it uses: the values are the proof and the two rules."
  (let* ((base (parse-rule (first *closure-rules*)))
         (step (parse-rule (second *closure-rules*)))
         (e12 (make-proof :fact (fact '(edge 1 2))))
         (e23 (make-proof :fact (fact '(edge 2 3))))
         (e12-again (make-proof :fact (fact '(edge 1 2))))
         (p12 (make-proof :fact (fact '(path 1 2)) :rule base :premises (list e12)))
         (p13 (make-proof :fact (fact '(path 1 3)) :rule step :premises (list p12 e23)))
         ;; a third level that uses the base rule and (edge 1 2) again
         (top (make-proof :fact (fact '(both 1 3)) :rule base
                          :premises (list p13 (make-proof :fact (fact '(path 1 2)) :rule base
                                                          :premises (list e12-again))))))
    (values top base step p13)))

(deftest proof-base-facts-are-the-leaves-each-once-sorted
  (multiple-value-bind (top base step p13) (sample-proof)
    (declare (ignore base step))
    (let ((leaves (proof-base-facts top)))
      (ok (every (lambda (f) (typep f 'constrained-fact)) leaves))
      (ok (equal (fact-forms leaves) '(((edge 1 2)) ((edge 2 3))))))
    (ok (equal (fact-forms (proof-base-facts p13)) '(((edge 1 2)) ((edge 2 3)))))
    ;; a base fact is its own leaf
    (ok (equal (fact-forms (proof-base-facts (make-proof :fact (fact '(edge 1 2))))) '(((edge 1 2)))))))

(deftest proof-base-facts-with-constraints
  ;; equal up to names counts once; the order is CONSTRAINED-FACT<
  (let* ((rule (parse-rule '(rule (q ?x) :- (p ?x) (r ?x))))
         (proof (make-proof :fact (fact '(q ?x) '(>= ?x 1))
                            :rule rule
                            :premises (list (make-proof :fact (fact '(r ?x) '(>= ?x 1)))
                                            (make-proof :fact (fact '(p ?v) '(>= ?v 0)))
                                            (make-proof :fact (fact '(r ?z) '(>= ?z 1)))
                                            (make-proof :fact (fact '(p 5)))))))
    (ok (same-facts-p (proof-base-facts proof)
                      (list (fact '(p 5)) (fact '(p ?x) '(>= ?x 0)) (fact '(r ?x) '(>= ?x 1)))))
    (ok (= 3 (length (proof-base-facts proof))))
    (ok (loop for (a b) on (proof-base-facts proof) while b always (constrained-fact< a b)))))

(deftest proof-rules-are-the-distinct-rules-root-first
  (multiple-value-bind (top base step p13) (sample-proof)
    (ok (equal (proof-rules top) (list base step)))
    (ok (equal (proof-rules p13) (list step base)))
    (ok (null (proof-rules (make-proof :fact (fact '(edge 1 2))))))))

(deftest proof-rules-are-distinct-by-identity
  ;; two rules read from the same form are two rules
  (let* ((a (parse-rule (first *closure-rules*)))
         (b (parse-rule (first *closure-rules*)))
         (proof (make-proof :fact (fact '(path 1 2)) :rule a
                            :premises (list (make-proof :fact (fact '(edge 1 2)) :rule b)))))
    (ok (equal (proof-rules proof) (list a b)))))

(deftest make-why-not-and-make-reason
  (let* ((rule (parse-rule (first *panel-rules*)))
         (premise (fact '(min-width nav 200)))
         (core (list '((<= 400 320) :rule 1) (list* '(>= ?w 9) :premise 0 (list premise))))
         (reason (make-reason :rule rule :kind :constraints :core core))
         (other (make-reason :rule rule :kind :no-match :literal '(slot-width top ?hi) :index 1))
         (answer (make-why-not :fact '(fits nav left 400) :reasons (list reason other))))
    (ok (typep answer 'why-not))
    (ok (typep reason 'reason))
    (ok (equal (why-not-fact answer) '(fits nav left 400)))
    (ok (equal (why-not-reasons answer) (list reason other)))
    (ok (eq (reason-rule reason) rule))
    (ok (eq (reason-kind reason) :constraints))
    (ok (null (reason-literal reason)))
    (ok (null (reason-index reason)))
    (ok (equal (reason-core reason) core))
    (ok (eq (reason-kind other) :no-match))
    (ok (equal (reason-literal other) '(slot-width top ?hi)))
    (ok (eql (reason-index other) 1))
    (ok (null (reason-core other)))
    (ok (null (why-not-reasons (make-why-not :fact '(unknown 1)))))))
