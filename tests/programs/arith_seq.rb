# 段階81: ブロックなしの step が返す ArithmeticSequence（docs/decisions/2026-12-04-arith-seq.md）
# Spinel は ArithmeticSequence を配列として作るので、begin・end・step・exclude_end?・next・== と、端を含まない空の列の
# first・last は CRuby と違う（reports/2026-12-04-arith-seq-array.md、回帰は tests/programs/spinel_bug_arith_seq_array.rb）。
# ここでは CRuby と Spinel が一致する使い方だけを書く

# 1 から n までの奇数
def odds_upto(n)
  1.step(n, 2).to_a
end

# a から b まで s ずつ進む列の長さ（CRuby は数えずに式で求める）
def step_count(a, b, s)
  a.step(b, s).size
end

# 同じ列の最後（これも式で求める）
def step_last(a, b, s)
  a.step(b, s).last
end

# 端を含まない Range を s ずつ進む列の和
def range_step_sum(a, b, s)
  (a...b).step(s).sum
end

# Range#% は step と同じ
def tenfold(a, b, s)
  ((a..b) % s).map { |x| x * 10 }
end

# 最後の k 個
def tail_of(a, b, s, k)
  a.step(b, s).last(k)
end

p odds_upto(9)
p odds_upto(0)
p step_count(1, 20, 4)
p step_count(20, 1, -4)
p step_count(1, 1, 3)
p step_count(5, 1, 2)
p step_last(1, 20, 4)
p step_last(20, 1, -4)
p step_last(5, 1, 2)
p range_step_sum(1, 10, 3)
p range_step_sum(1, 1, 3)
p tenfold(1, 10, 4)
p tail_of(1, 20, 4, 2)
p tail_of(1, 20, 4, 9)
p tail_of(10, 1, -3, 3)
p (0..1).step(0.25).to_a
p 1.0.step(2.0, 0.5).size
p 1.step(10.0, 2.5).to_a
p 5.step(1, -1).first(3)
p 1.step(20, 4).select { |x| x.odd? }
1.step(20, 4).each_slice(2) { |pair| p pair }
p 1.step(20, 4).each_with_index.to_a
p 1.step(20, 4).include?(9)
p (1..10).step(3).take_while { |x| x < 8 }
t = 0
1.step(10, 3).each { |x| t += x }
p t
begin
  1.step(10, 0)
rescue ArgumentError => e
  puts e.message
end
begin
  (1..10).step(0.0)
rescue ArgumentError => e
  puts e.message
end
