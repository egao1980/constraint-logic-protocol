(defpackage #:constraint-logic-protocol/tests
  (:use #:cl #:rove #:constraint-logic-protocol)
  (:local-nicknames (#:lp #:logic-protocol)
                    (#:op #:optimize-protocol))
  (:import-from #:constraint-logic-protocol/conformance
                #:make-counting-store
                #:counting-store-calls
                #:counting-store-budget)
  (:export #:run-protocol-tests))
