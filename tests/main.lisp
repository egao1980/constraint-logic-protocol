(in-package #:constraint-logic-protocol/tests)

(defun run-protocol-tests ()
  "Run the protocol's own tests. True when every test passed."
  (and (rove:run-suite '#:constraint-logic-protocol/tests) t))
