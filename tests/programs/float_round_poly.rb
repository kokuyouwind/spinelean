# spinel-bug: reports/2026-11-30-float-round-poly-receiver.md
# 段階9: Integer か Float かが実行時まで決まらない値（Spinel の poly）の x.round(n) を、Spinel は
# round(x * 10^n) / 10^n だけで計算し、CRuby の round_half_up の補正をしない。1.005.round(2) は CRuby では 1.01、ここでは 1.0。
# 型が Float に決まる場所（リテラルや Float だけが渡る変数）の round(n) は CRuby と同じ答えになる
def pick(b, x)
  if b
    1
  else
    x
  end
end

def show(v, n)
  v.round(n)
end
puts pick(true, 2.5) + 1
puts show(pick(false, 2.5), 1)
puts show(pick(false, 1.005), 2)
puts show(pick(false, 64.781995), 5)
