# 段階97: Float の Range の仕様の例（lean/SpinelSem/Specs/FloatRangeSpec.lean）

# 0.0 以上 1.0 以下か（include? は端を含む）
def in_unit?(x)
  (0.0..1.0).include?(x)
end

# 点数を区分けする（case/when の Float の範囲。端を含まない範囲 ... でつなぐ）
def grade(score)
  case score
  when 0.0...60.0 then "C"
  when 60.0...80.0 then "B"
  when 80.0..100.0 then "A"
  else "?"
  end
end

# a から b まで幅 s で刻んだ値の和（Float の step）
def step_sum(a, b, s)
  t = 0.0
  (a..b).step(s) { |x| t += x }
  t
end

# Float から始まる Range は繰り返せない（uniq は TypeError）
def iter_error(a, b)
  begin
    (a..b).uniq
    "none"
  rescue TypeError => e
    e.message
  end
end

p in_unit?(0.5)
p in_unit?(1.0)
p in_unit?(1)
p in_unit?(-0.25)
p grade(59.5)
p grade(60.0)
p grade(79.99)
p grade(80)
p grade(100.5)
p step_sum(0.0, 1.0, 0.25)
p step_sum(1.0, 2.0, 0.3)
p step_sum(1, 2.5, 0.5)
p (0.0..1.0).step(0.25).to_a
p iter_error(1.0, 3.0)
p iter_error(0.5, 1)
