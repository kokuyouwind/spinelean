# 引数の数や型が合わない呼び出しの例外（docs/decisions/2026-12-25-argument-errors.md）
def letters_in(text, set)
  text.count(set)
rescue TypeError
  0
end

def report
  puts yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

p letters_in("banana", "an")
p letters_in("banana", 3)
p letters_in("banana", nil)
report { "banana".strip(1) }
report { "banana".rindex(nil) }
report { [3, 1].first(:a) }
report { { a: 1 }.fetch }
report { 12.gcd(2.5) }
report { Rational(7, 3).round(nil) }
report { [1].cycle("x") { |v| v } }
report { "banana".tr("c-a", "x") }
p RuntimeError.new("").detailed_message, StandardError.new("").detailed_message
