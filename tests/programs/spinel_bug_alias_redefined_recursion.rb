# spinel-bug: reports/2026-12-07-alias-redefined-recursion.md
# トップレベルのメソッドを alias で写したあと元の名前を定義し直すと、Spinel では写した本体の中の再帰呼び出しが
# 古い本体を呼ぶ（CRuby は呼び出しのときに名前で探すので、新しい本体を呼んで 101）。クラスの中の alias では起きない
def f(n) = n == 0 ? 1 : f(n - 1) + 1
alias g f
def f(n) = 100
p g(3)
