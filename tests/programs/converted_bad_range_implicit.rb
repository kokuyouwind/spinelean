# lean-out-of-model: cruby
# spinel-bug: reports/2026-12-29-character-set-check-order.md
# to_str を意味論が尋ねる読み方（本体のある例外クラスがあるとき）。1つ変換するごとに範囲を調べる形は意味論にないので、違う値を出さずに止まる
class S < StandardError
  def initialize(lack)
    super("short")
  end
end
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
