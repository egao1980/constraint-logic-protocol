(defsystem "constraint-logic-protocol"
  :version "0.4.0"
  :description "Rules with linear constraints (constraint Datalog) on logic-protocol and optimize-protocol: :where literals, constrained facts, queries whose answers are constraint sets, explain and why-not, the constraint store, behind a CLOS backend protocol (stack-clp)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "logic-protocol" "0.9.0")
               (:version "optimize-protocol" "0.8.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "conditions")
               (:file "terms")
               (:file "kinds")
               (:file "store")
               (:file "projection")
               (:file "rules")
               (:file "facts")
               (:file "delta")
               (:file "analysis")
               (:file "backend")
               (:file "proofs")
               (:file "programs")
               (:file "update")
               (:file "optima"))
  :in-order-to ((test-op (test-op "constraint-logic-protocol/tests"))))

(defsystem "constraint-logic-protocol/conformance"
  :version "0.4.0"
  :description "The conformance suite every constraint-logic-protocol backend runs on itself; logic-backend-datalog and optimize-backend-simplex are its oracles"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("constraint-logic-protocol"
               (:version "logic-backend-datalog" "0.8.1")
               (:version "optimize-backend-simplex" "0.4.0")
               ;; the zero-one backend of a store, in the suite only: the protocol does not load it
               "optimize-protocol/sat"
               (:version "sat-protocol" "0.6.1")
               (:version "sat-backend-cdcl" "0.5.0")
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests/conformance"
  :components ((:file "package")
               (:file "helpers")
               (:file "datalog")
               (:file "constraints")
               (:file "termination")
               (:file "explain")
               (:file "conditions")
               (:file "review")
               (:file "update")
               (:file "kinds")
               (:file "optima")))

(defsystem "constraint-logic-protocol/tests"
  :version "0.4.0"
  :description "constraint-logic-protocol's own tests, on a stand-in backend where one is needed"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("constraint-logic-protocol"
               "constraint-logic-protocol/conformance"
               (:version "optimize-backend-simplex" "0.4.0")
               "optimize-protocol/acceptance"
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests"
  :components ((:file "package")
               (:file "stand-in")
               (:file "rules")
               (:file "facts")
               (:file "store")
               (:file "analysis")
               (:file "programs")
               (:file "proofs")
               (:file "conditions")
               (:file "review")
               (:file "review2")
               (:file "update")
               (:file "kinds")
               (:file "kinds-store")
               (:file "review3")
               (:file "optima")
               (:file "review4")
               (:file "main"))
  :perform (test-op (o c)
                    (unless (symbol-call :constraint-logic-protocol/tests :run-protocol-tests)
                      (error "tests failed for ~A" (component-name c)))))
