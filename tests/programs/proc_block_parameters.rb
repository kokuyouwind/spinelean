# ブロックを受け取る Proc の `f.call(x) { … }`（docs/decisions/2026-12-27-block-forms.md）
def try
  p yield
rescue ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

add = lambda { |x, y, &b| b ? b.call(x + y) : x + y }
p add.call(1, 2), add.call(1, 2) { |v| -v }, add.curry[1].call(5) { |v| [v] }
try { add.call(1) { 0 } }
def feed(&c) = c.call(5) { |z| z + 100 }
p feed { |v, &b| [v, b.call(1)] }
p [3].map { |v, &b| [v, b] }

# 中で呼ぶ Proc には渡らない
inner = lambda { |x, &b| b ? [:inner, b.call(x)] : x }
outer = proc { |x| inner.call(x) }
p outer.call(1) { :lost }
