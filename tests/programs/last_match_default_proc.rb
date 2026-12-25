# default_proc= のあるファイルでも、x[k] に渡した正規表現が、呼んだメソッドの $1 と $~ を変える（docs/decisions/2026-12-25-rewrite-mistakes.md）

table = {}
table.default_proc = ->(hash, key) { hash[key] = key.to_s * 2 }

def pick(x, key)
  "seed" =~ /s(.)/
  [x[key], $1]
end

def width(line)
  "seed" =~ /s(.)/
  value = line[/=(\d+)/]
  [value, $1]
end

p pick("w=10px", /=(\d+)/)
p pick("w=10px", /q/)
p pick("abc", 1)
p pick("abc", "b")
p pick(table, 3)
p pick([4, 5], 1)
p width("w=10px")
p width("none")
p table
