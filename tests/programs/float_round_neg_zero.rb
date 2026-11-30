# spinel-bug: reports/2026-11-30-float-round-literal-digits-negative-zero.md
# 段階9: -0.001.round(2) は CRuby では -0.0。Spinel は桁数がリテラルのときだけ 0.0 にする（変数なら -0.0）。
# 意味論の Spinel モードでは、0 でない値から -0.0 になる round(n) を対象外にしている
x = -0.001
n = 2
puts x.round(n)
puts x.round(2)
