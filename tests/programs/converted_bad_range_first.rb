# spinel-bug: reports/2026-12-29-character-set-check-order.md
# 文字の集まりを to_str で変換して並べる形。1つ変換するごとに範囲を調べる
class Chars
  def initialize(s) = @s = s

  def to_str
    print "to_str "
    @s
  end
end

def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

try { "banana".count(Chars.new("c-a"), Chars.new("b-z")) }
try { "banana".delete(Chars.new("c-a"), Chars.new("b-z")) }
try { "xxabxx".strip(Chars.new("c-a"), Chars.new(3)) }
