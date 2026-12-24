# spinel-bug: reports/2026-12-24-undef-operators.md
# クラスで undef した演算子を呼ぶ（docs/decisions/2026-12-24-record-class-methods.md）
class Token
  undef ==, eql?
end

def try
  p yield
rescue NoMethodError
  puts "NoMethodError"
end

token = Token.new
try { token == 1 }
try { token.eql?(token) }
