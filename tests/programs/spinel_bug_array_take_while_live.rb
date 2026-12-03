# spinel-bug: reports/2026-12-03-array-take-while-live.md
# Array#take_while・drop_while は最後にいまの配列から切り出すので、ブロックが配列を書き換えると結果に映るはずが、Spinel は渡した要素を集める
b = [3, 4, 5]
p b.take_while { |x| b[0] = 9; x < 5 }
e = [1, 2, 3]
p e.drop_while { |x| e[0] = 9; false }
