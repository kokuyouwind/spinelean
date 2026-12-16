# Spinel が CRuby と違う Math の関数（docs/decisions/2026-12-15-math-module.md）。
# Math.log(x, b): CRuby は log2(x) / log2(b)（math.c の rb_math_log）、Spinel は log(x) / log(b) なので、丸めが違うことがある
# （Math.log(1000, 10) は CRuby 3.0、Spinel 2.9999999999999996）。
# Math.ldexp(x, n) の int に収まらない n: CRuby は NUM2INT で RangeError、Spinel は (int) に変換して C の ldexp を呼ぶ。
# spinel-bug: reports/2026-12-15-math-log-base-ldexp.md
p Math.log(1000, 10)
p Math.log(0.001, 10)
[2**31, -(2**31) - 1].each do |n|
  begin
    p Math.ldexp(1.0, n)
  rescue RangeError => e
    puts e.message
  end
end
