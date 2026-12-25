(defpackage #:constraint-logic-protocol/conformance
  (:use #:cl #:rove #:constraint-logic-protocol)
  (:local-nicknames (#:lp #:logic-protocol)
                    (#:op #:optimize-protocol)
                    (#:datalog #:logic-backend-datalog)
                    (#:simplex #:optimize-backend-simplex))
  (:export #:run-conformance
           #:*backend*
           ;; a store that counts its questions and whose budget can be set; the protocol's own tests use it too
           #:counting-store
           #:make-counting-store
           #:counting-store-calls
           #:counting-store-budget))
