# Method の owner を読むファイルでも、x[k] と k === x が、呼んだメソッドの $1 を変える（docs/decisions/2026-12-25-rewrite-mistakes.md）

def plus_one(a) = a + 1

def at(x, key)
  "seed" =~ /s(.)/
  [x[key], $1]
end

def part(x, key, group)
  "seed" =~ /s(.)/
  [x[key, group], $1]
end

def same(key, x)
  "seed" =~ /s(.)/
  [key === x, $1]
end

plus = method(:plus_one)
p at("w=10px", /=(\d+)/)
p at("w=10px", /q/)
p at(plus, 3)
p at([4, 5], 1)
p part("w=10px", /=(\d+)(px)/, 2)
p part([4, 5, 6], 1, 2)
p same(/=(\d+)/, "w=10px")
p same(/q/, "w=10px")
p same(plus, 4)
p same(4, 4)
p plus.owner
