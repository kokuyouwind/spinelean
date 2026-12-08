# spinel-bug: reports/2026-12-08-ewi-enumerator-one-param-block.md
# 変数に入れた each_with_index の Enumerator の uniq・to_h に、引数1つのブロックを渡す（docs/decisions/2026-12-08-enumerator-values.md）。
# CRuby は uniq・to_h のブロックに要素と添字を分けて渡す（x は要素）。Spinel は uniq で要素だけを集め、to_h で [要素, 添字] を渡す
e = [5, 6].each_with_index
p(e.uniq { |x| x % 2 })
p(e.to_h { |x| [x, x] })
