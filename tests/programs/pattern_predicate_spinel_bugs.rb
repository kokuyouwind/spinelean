# パターンを渡した `any?`・`all?`・`none?`・`one?` で、CRuby と Spinel が違うもの（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-24-pattern-predicate-no-stop.md
# Spinel は、答えが決まったあとも残りの要素の `==` を呼ぶ
class Probe
  def ==(other)
    puts "called with #{other}"
    false
  end
end

puts [2, Probe.new].any?(2)
puts [1, Probe.new].all?(2)
puts [2, Probe.new].none?(2)
puts [2, 2, Probe.new].one?(2)
