# 段階21: 自分を含む配列・Hash の to_s（CRuby の rb_exec_recursive。表示の途中でまた出てきたら [...]・{...}）
b = [1]
b.push(b)
puts b.to_s
c = [1, [2]]
c[1].push(c)
puts c.inspect
h = {1 => 2}
h[3] = h
puts h
puts [h].to_s
g = {1 => [5]}
g[1].push(g)
puts g
puts [g].inspect
x = [g]
puts x
k = {}
y = [k]
k[1] = y
puts y
puts "#{k}"
