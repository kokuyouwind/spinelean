# 段階21（配列と入れ子のコレクションの表示）の目標プログラム。定理は lean/SpinelSem/Specs/ShowTable.lean。
# docs/decisions/2026-12-01-show-collections.md

# i * 1, i * 2, ..., i * n の行
def row(i, n)
  r = []
  j = 1
  while j <= n
    r.push(i * j)
    j += 1
  end
  r
end

# n 行の掛け算の表（配列の配列）
def table(n)
  t = []
  i = 1
  while i <= n
    t.push(row(i, n))
    i += 1
  end
  t
end

# 配列の文字列表示
def show(xs)
  xs.to_s
end

# 配列を puts で出し（入れ子は平らにして1要素1行）、要素の数を返す
def dump(xs)
  puts xs
  xs.size
end

t = table(3)
puts show(t)
puts dump(t)
puts show([1, -2, 30])
t.each_with_index { |r, i| puts "#{i + 1}: #{r}" }
puts({"rows" => t.size, "last" => t[2], "empty" => [], "nested" => {1 => [nil, "a"]}})
