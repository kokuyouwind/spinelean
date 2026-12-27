# rescue に書いた、例外クラスの名前でない式（docs/decisions/2026-12-27-core-inheritance.md）
module Retryable; end

class Timeout1 < StandardError
  include Retryable
end

class Refused < StandardError
  include Retryable
  def initialize(host = "h") = super("refused by #{host}")
end

RETRY = [Timeout1, KeyError].freeze

def attempt(kinds, one)
  yield
rescue *kinds => e
  puts "kinds #{e.class}"
rescue one
  puts "one #{$!.message}"
rescue RangeError, Refused => e
  puts "range #{e.message}"
else
  puts "fine"
ensure
  puts "done"
end

attempt(RETRY, TypeError) { raise Timeout1 }
attempt(RETRY, TypeError) { { a: 1 }.fetch(:b) }
attempt([], TypeError) { raise TypeError, "t" }
attempt([], TypeError) { raise Refused, "x" }
attempt([], TypeError) { 1 }

begin
  raise Refused, "y"
rescue Retryable => e
  puts "retryable #{e.message}"
end

begin
  attempt([], ArgumentError) { raise IndexError, "out" }
rescue IndexError => e
  puts "outside #{e.message}"
end

begin
  begin
    raise "first"
  rescue NotDefined
    puts "never"
  end
rescue NameError => e
  puts e.class
  puts e.message
end

begin
  begin
    raise "second"
  rescue 5
    puts "never"
  end
rescue TypeError => e
  puts e.message
end
