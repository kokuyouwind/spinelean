# Set の `select!`・`map!` などのブロックが、例外を投げたり、受け手を読んだりする
require "set"

def filtered(t)
  t.select! do |z|
    raise "stop" if z == 3
    z != 1
  end
rescue RuntimeError => e
  p e.message
end

a = Set[2, 3, 4]
filtered(a)
p a

b = Set[1, 2, 3]
p(b.map! { |z| b.size + z })
p b
