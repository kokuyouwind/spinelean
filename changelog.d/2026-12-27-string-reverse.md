### Fixed

- In a file that redefines `String#reverse`, the message of a rescued `NoMethodError` shows the name of the method that was called. It showed the result of the new `reverse`.
