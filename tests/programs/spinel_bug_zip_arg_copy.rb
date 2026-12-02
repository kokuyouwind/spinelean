# spinel-bug: reports/2026-12-02-zip-arg-not-copied.md
# Array#zip は、はじめに引数の配列を受け手の長さまで写してから回る（CRuby の take_items）。
# Spinel はブロックの中での引数の書き換えと、受け手が伸びたあとの引数の要素を見てしまう。
b = [4, 5, 6]
[1, 2, 3].zip(b) { |x, y| b[2] = 9; p [x, y] }
a = [1, 2]
b = [4, 5, 6]
a.zip(b) { |x, y| a << 7 if a.size < 3; p [x, y] }
