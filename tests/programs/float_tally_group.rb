# 段階94: Float のキーの tally と group_by（-0.0 と 0.0 は同じキーで先に出たほうが残る。NaN は多くても1つ）

# 値ごとの数
def count_f(xs)
  xs.tally
end

# 値ごとに集める
def group_f(xs)
  xs.group_by { |x| x }
end

# 符号だけを残したキー（0.0 か -0.0、NaN は NaN）で集める
def group_zero(xs)
  xs.group_by { |x| x * 0.0 }
end

# 小数点以下を切り捨てた Float で集める
def group_floor(xs)
  xs.group_by { |x| x.floor.to_f }
end

nan = 0.0 / 0.0
p count_f([1.5, -0.0, 1.5, 0.0, 2.0, -0.0])
p count_f([0.0, nan, 0.0])
p count_f([])
p count_f([3, 3.0, 3])
p group_f([-0.0, 1.0, 0.0, 1.0])
p group_f([nan, 2.5])
p group_zero([1.5, -2.0, 3.0, -0.5])
p group_zero([-1.0, nan, 2.0])
p group_floor([1.2, 1.9, 2.5, -0.5, 2.0])
t = count_f([0.0, -0.0])
p t[-0.0]
p t.keys
g = group_zero([-3.0, 4.0])
p g.size
p g[0.0]
