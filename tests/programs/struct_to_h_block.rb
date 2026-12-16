# Struct・Data のブロックつき to_h（docs/decisions/2026-12-16-struct-string-more.md）
S = Struct.new(:a, :b)
s = S.new(1, 2)
p s.to_h { |k, v| [v, k] }
p s.to_h { |k| [k, k] }
p s.to_h { |k, v| [k.to_s, v * 10] }
p s.to_h { |k, v| [:same, v] }
n = 0
p s.to_h { |k, v| n += v; [k, n] }
p n
# ブロックがメンバーを書き換えると、後のメンバーはそのときの値
t = S.new(1, 2)
p t.to_h { |k, v| t.b = 5 if k == :a; [k, v] }
D = Data.define(:x, :y)
p D.new(x: 3, y: 4).to_h { |k, v| [v, k] }
