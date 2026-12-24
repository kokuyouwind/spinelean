# 組み込みのメソッドが、引数の to_int・to_str・to_hash を、CRuby と同じところで同じ順に呼ぶ
# （docs/decisions/2026-12-25-argument-conversions.md）。
class Count
  def initialize(n)
    @n = n
  end

  def to_int
    puts "to_int #{@n}"
    @n
  end
end

class Label
  def initialize(text)
    @text = text
  end

  def to_str
    puts "to_str #{@text}"
    @text
  end
end

class Options
  def initialize(size)
    @size = size
  end

  def to_hash
    puts "to_hash"
    { size: @size }
  end
end

class Plain
end

def try
  p yield
rescue TypeError, ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

# 変換できない値。固定した Spinel は、クラスのわかる値ならコンパイルのときに断るので、配列から取り出す
plain, count, label = [Plain.new, Count.new(1), Label.new("2"), 0].first(3)

xs = [10, 20, 30, 40]
try { xs[Count.new(1)] }
try { xs.first(Count.new(2)) }
try { xs[Count.new(1), Count.new(2)] }
try { xs.rotate(Count.new(1)) }
try { xs.values_at(0, Count.new(3)) }
try { xs[plain] }
try { xs.take(label) }

ys = [1, 2, 3]
ys[Count.new(0)] = 9
ys[Count.new(2)] = 8
p ys

try { "ab" + Label.new("cd") }
try { "abcabc".index(Label.new("c")) }
try { "a-b-c".split(Label.new("-")) }
try { "abc".start_with?(Label.new("ab")) }
try { "hello".tr(Label.new("l"), Label.new("L")) }
try { %w[a b].join(Label.new("+")) }
try { "ab" + plain }
try { "ab" + count }

try { { size: 1, color: 2 }.merge(Options.new(5)) }
try { { size: 1 }.merge(plain) }
h = { size: 1 }
h.merge!(Options.new(7), { color: 3 })
p h

def sized(size: 0) = size
p sized(**Options.new(4))

try { Integer(Count.new(8)) }
try { Integer(Label.new("12")) }
try { Integer(plain) }
try { Array.new(Count.new(2), 0) }
