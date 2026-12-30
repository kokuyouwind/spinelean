# 演算子を定義したファイルにある、演算子の動きに関わらない書き方: `instance_methods` という変数・自作の `load`・
# 使い切る Range と `%`・読まれない演算子の名前・条件の中の定義
class Log
  attr_reader :lines

  def initialize = @lines = []
  def load = @lines.size
  def [](i) = @lines[i]

  def <<(line)
    @lines.push(line)
    self
  end

  def +(other) = Log.new << lines.size + other
end

class Flags
  def initialize(h) = @h = h
  def [](k) = @h[k]
  def method_defined?(name) = self[name]
end

log = Log.new
log << 4 << 5
instance_methods, rest = log.lines.partition { |x| x.even? }
p instance_methods, rest, log.load, log[1]
p (1..log.load).map { |i| i % 2 }
p (log + 7).lines
p Flags.new({ a: 1 }).method_defined?(:a)
