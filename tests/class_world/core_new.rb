# 組み込みのクラスの作り方と例外のクラスを、クラスの表の読み方で読む
# （docs/decisions/2027-01-02-world-outside.md）

def try
  p yield
rescue StandardError, ScriptError => e
  puts "#{e.class}: #{e.message}"
end

# 既定値のブロック
class Counter < Hash
  def initialize(*a, **k, &b) = (super; self[:made] = true)
end
memo = Hash.new { |h, n| h[n] = n < 2 ? n : h[n - 1] + h[n - 2] }
try { [memo[30], memo.size, memo.default, memo.default_proc.class] }
try { c = Counter.new { |_, k| [k] }; [c[:made], c[:x], c.size, c.class] }
try { Hash.new(1) { 2 } }
try { h = Hash.new(3); h.default_proc = proc { |_, k| k }; [h[:a], h.default] }

# 組み込みのクラスの new と変換
try { [String.new("ab", capacity: 9), Array.new(3) { |i| i * i }, Array.new(2, :x), Regexp.new("a.c", Regexp::IGNORECASE).match?("ABC")] }
try { Array.new(-1) }
try { Array.new(2**62) }
try { Array.new(2**70) }
try { Regexp.new("(a") }
try { [Integer("z", exception: false), Float("1.5", exception: false), Complex(1, 2.5), Rational(3r, 2)] }
try { [Time.at(1_000_000_000).utc.year, Time.utc(2027, 1, 2).to_i, Time.at(5) < Time.at(6)] }
try { [BasicObject.new == 3, BasicObject === BasicObject.new] }

# 例外のクラス
try { raise NotImplementedError }
try { raise LoadError, "no file" }
begin
  raise NotImplementedError, "later"
rescue StandardError
  puts "standard"
rescue ScriptError => e
  p [e.class.superclass, e.message]
end
