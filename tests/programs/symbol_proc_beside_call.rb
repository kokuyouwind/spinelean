# lean-out-of-model: cruby
# spinel-bug: reports/2026-12-28-symbol-proc-keywords.md
# 自作の call があるファイルで、Symbol から作った Proc にキーワードを渡す（docs/decisions/2026-12-30-core-and-conversion-stops.md）

class Own
  def tag(*a) = [:own, a.size]
  alias call tag
end
own = Own.new
p own.call(2.5, half: :even)

class Meter
  def read(a, unit: "m") = "#{a}#{unit}"
end
q = :read.to_proc
puts q.call(Meter.new, 1, unit: "km")
