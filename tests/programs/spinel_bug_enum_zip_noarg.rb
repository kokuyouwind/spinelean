# spinel-bug: reports/2026-12-02-enum-zip-noarg-yields-array.md
# 引数なしの Enumerable#zip（Range・Hash・include Enumerable したクラス）は、要素そのものをブロックに渡す（CRuby の enum_yield_array）。
# Spinel は1要素の配列を渡す。Array#zip は CRuby も1要素の配列を渡す。
(1..2).zip { |a| p a }
{ a: 1 }.zip { |a| p a }
[1, 2].zip { |a| p a }
