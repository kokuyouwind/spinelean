# spinel-bug: reports/2026-12-28-symbol-proc-keywords.md
# Symbol から作った Proc は、キーワード引数もメソッドに渡す
class Meter
  def read(a, unit: "m") = "#{a}#{unit}"
end
q = :read.to_proc
puts q.call(Meter.new, 1, unit: "km")
puts q.call(Meter.new, 2)
r = :round.to_proc
p r.call(2.5, half: :even)
