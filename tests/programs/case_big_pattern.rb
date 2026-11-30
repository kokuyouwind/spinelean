# lean-out-of-model: spinel
# 段階10: when のパターンが int64 の外の Integer のリテラル。Spinel は Bignum にして CRuby と一致する。
# Lean の Spinel モードは、リテラルと同じく意味論の対象外にする（big_literal.rb と同じ扱い）
x = 3
puts(case x when 99999999999999999999 then "big" when 3 then "three" end)
