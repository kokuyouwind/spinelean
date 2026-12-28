# spinel-bug: reports/2026-12-28-struct-to-h-optional.md
# 引数が2つだけのブロックなら、途中で書き換えたメンバーの値も渡る
S = Struct.new(:a, :b)
t = S.new(1, 2)
p t.to_h { |k, v| t.b = 5 if k == :a; [k, v] }
p t.to_h { |k, v = 9| [v, k] }
