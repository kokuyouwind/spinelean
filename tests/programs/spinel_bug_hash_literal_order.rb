# spinel-bug: reports/2026-12-02-hash-literal-value-call-before-key.md
# 段階36: Hash リテラルの値が引数を2つ以上とる呼び出しのとき、Spinel はその最初の引数をキーより先に評価する。
# CRuby と Lean の両モードは 1、2、3 の順に出す。Spinel は 2、1、3 の順に出す。
def m0(a, b, c)
  a
end
h = {p(1) => m0(p(2), 7, p(3))}
puts h.size
