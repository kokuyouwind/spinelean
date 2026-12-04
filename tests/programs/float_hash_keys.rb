# 段階89: -0.0 と NaN を Hash のキーにする（eql? と hash: -0.0 は 0.0 と同じキー、NaN は同じオブジェクトどうしだけが等しい）

# Float の重複を取り除く（-0.0 と 0.0 は同じとみなし、先に出たほうを残す）
def dedup_f(xs)
  xs.uniq
end

# 値ごとの数（-0.0 は 0.0 と同じキー）
def count_f(xs)
  xs.tally
end

# キー k の値（なければ既定値）
def look(h, k)
  h[k]
end

# ys にある Float を取り除いた新しい配列（eql? で比べる）
def drop_f(xs, ys)
  xs - ys
end

nan = 0.0 / 0.0
z = -0.0
p dedup_f([0.0, -0.0, 1.5, 0.0])
p dedup_f([-0.0, 2.5, 0.0])
p dedup_f([1.0, nan, 1.0, -0.0])
p count_f([0.0, -0.0, 2.0, -0.0])
p count_f([nan, 1.0, 1.0])
h = { 0.0 => "zero", 1.5 => "x" }
p look(h, z)
p look(h, 0.0)
p h.key?(z)
p h.fetch(z)
h[z] = "neg"
p h
p h.delete(z)
p h
g = { z => 1 }
g[0.0] = g[0.0] + 1
p g
p g.key?(nan)
p look(g, nan)
g[nan] = 7
p g
p g.size
p g.keys
p({ 0.0 => 1 } == { z => 1 })
p({ z => 1, 2.0 => 3 } == { 2.0 => 3, 0.0 => 1 })
p({ nan => 1 } == { 0.0 => 1 })
p drop_f([0.0, 1.0, -0.0, 2.0], [z])
p drop_f([nan, 1.0], [1.0])
p drop_f([1.0, 2.0], [nan, 2.0])
p [-0.0, 3, -0.0].group_by { |x| x }
p [1.5, -0.0, 2.5].uniq { |x| x * 0.0 }
k = { -0.0 => :a, 0.0 => :b }
p k
begin
  {}.fetch(z)
rescue KeyError => e
  puts e.message
end
