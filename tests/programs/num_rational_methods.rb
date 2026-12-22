# Integer・Float の割り算の仲間に Rational を渡す（docs/decisions/2026-12-23-cruby-mismatches.md）。
# CRuby は `coerce` で揃えてから計算する: Float は Rational を to_f に、Integer は自分を Rational にする
def fl(x) = x
def show(label)
  print label, ": "
  p yield
rescue ZeroDivisionError => e
  puts "ZeroDivisionError #{e.message}"
end
r = Rational(2, 3)
show("f modulo") { fl(1.75).modulo(r) }
show("-f modulo") { fl(-1.75).modulo(r) }
show("f modulo 0") { fl(1.75).modulo(Rational(0, 1)) }
show("f %") { fl(1.75) % r }
show("f fdiv") { fl(1.75).fdiv(r) }
show("f quo") { fl(1.75).quo(r) }
show("f fdiv 0") { fl(-1.75).fdiv(Rational(0, 1)) }
show("f div") { fl(1.75).div(r) }
show("f remainder") { fl(1.75).remainder(r) }
show("-f remainder") { fl(-1.75).remainder(r) }
show("f divmod") { fl(1.75).divmod(r) }
show("i modulo") { fl(7).modulo(r) }
show("-i modulo") { fl(-7).modulo(r) }
show("i modulo neg") { fl(7).modulo(Rational(-2, 3)) }
show("i modulo 1/2") { fl(7).modulo(Rational(1, 2)) }
show("i modulo 0") { fl(7).modulo(Rational(0, 1)) }
show("i divmod") { fl(7).divmod(r) }
show("i divmod 0") { fl(7).divmod(Rational(0, 1)) }
show("i <=>") { [fl(3) <=> r, fl(0) <=> r, fl(2) <=> Rational(2, 1)] }
