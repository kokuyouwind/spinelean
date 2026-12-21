# ArithmeticSequence の inspect は作ったときの書き方を出す（docs/decisions/2026-12-21-aseq-inspect.md）。
# Range#step の幅の省略（CRuby 3.4 から 1）と、Range#compact・ブロックつきの to_set もここで確かめる

# Integer・Float の step（位置の引数とキーワード引数）
p 1.step
p 1.step(10)
p 1.step(10, 3)
p 1.step(nil)
p 1.step(nil, 2)
p(-1.step(3))
p 1.step(by: 2)
p 1.step(to: 5)
p 1.step(to: 5, by: 2)
p 1.step(by: 2, to: 5)
p 1.0.step
p 2.5.step(4.0)
p 1.step(3, 0.5)

# Range の step と %（レシーバの Range は括弧でくくる）
p (1..5).step
p (1...4).step
p (1..5).step(2)
p (1..).step(2)
p (1.0..2.0).step(0.5)
p((1..5) % 2)
p((1.0..2.0) % 0.5)
p((1..5) % 2.0)

# 幅を省いた Range#step は step(1) と同じ列
p (1..5).step.to_a
p (1..5).step.size
p (1..5).step == (1..5).step(1)
p ((1..5) % 2) == (1..5).step(2)
p (1.0..2.0).step.to_a
(1..3).step { |v| p v }

# 配列の中・変数に入れた列
e = 1.step(10, 3)
p e
p [1.step(3), (1..2).step]
p e.size
p e.last

# Range#compact と、ブロックつきの to_set
p (1..5).compact
p (1...1).compact
p((1..5).to_set { |v| v * 2 })
p([1, 2, 3].to_set { |v| v % 2 })
p({ a: 1, b: 2 }.to_set { |k, v| v })
# ブロックの値は呼ぶたびに Set に入れる（あとで書き換えた String は前の値に映らない）
s = "a" + ""
p([1, 2].to_set { |i|
  s.replace("b") if i == 2
  s
}.to_a)
