# 段階4: 配列の組み込みメソッドとエイリアス（同じ配列を2つの変数が指す）
a = [3, 1, 2]
puts a.size
puts a.length
puts a[0]
puts a[-1]
puts a[5] == nil
puts a[-4] == nil
a[1] = 10
b = a
b[0] = 99
puts a[0]
puts a.push(7).size
puts a.pop
puts a.size
a[5] = 4
puts a.size
puts a[4] == nil
puts [].pop == nil
puts a == b
c = [[1, 2], [3]]
c[1].push(4)
puts c[1].size
puts (a[0] = 5)
