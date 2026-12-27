# 呼ぶメソッドの名前と、渡すブロックが、動かすときに決まる呼び出し（docs/decisions/2026-12-27-runtime-calls.md）。
# 仕様: lean/SpinelSem/Specs/MeterReading.lean（どの Integer のメーターでも、read は名前のとおりのメソッドの値を返す）
class Meter
  def initialize(n) = @n = n
  def doubled = @n * 2
  def raised = @n + 1
end

def read(meter, name) = meter.send(name)

m = Meter.new(20)
%w[doubled raised].each { |name| p read(m, name) }
p read(Meter.new(-3), :raised)
