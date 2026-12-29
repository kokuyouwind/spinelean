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

try { "banana".count(Chars.new("a-m"), Chars.new("b-z")) }
try { "banana".delete(Chars.new("a-n"), Chars.new("z-b")) }
try { "aabbcc".squeeze("a-c", Chars.new("b-z")) }
try { "xxabxx".strip(Chars.new("w-y"), Chars.new("x")) }
try { String.new(capacity: "a", encoding: "a") }
