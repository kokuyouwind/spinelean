# make coverage で見つけた意味論の誤りの回帰（2026-12-05）
# クラスのメソッドと initialize の既定引数（Spinel の test/default_args.rb などと同じ形）
class Counter
  def initialize(start = 0)
    @n = start
  end

  def n
    @n
  end
end

class Greeter
  def hello(name = "world", mark = "!")
    "Hello, #{name}#{mark}"
  end
end

class GreeterChild < Greeter
end

class Wrapper
  def initialize(seed)
    @base = seed
  end

  def grab(target = @base * 10)
    target
  end
end

class Base
  def run(i)
    i
  end
end

class Child < Base
  def initialize(n = 3)
    super()
    @n = n
  end

  def val
    @n
  end

  def run(i = 5)
    super(i) + 1
  end
end

puts Counter.new.n
puts Counter.new(7).n
puts Greeter.new.hello
puts Greeter.new.hello("Ruby")
puts GreeterChild.new.hello("Ruby", "?")
puts Wrapper.new(3).grab
puts Wrapper.new(3).grab(1)
puts Child.new.val
puts Child.new(4).val
puts Child.new.run
puts Child.new.run(10)

# 引数なしの Data#with は受け手そのもの
P = Data.define(:x, :y)
a = P.new(x: 1, y: 2)
d = a.with
p [d.x, d.y]
e = a.with(y: 5)
p [e.x, e.y]

# String#-@
s = -"foo"
puts s
puts "#{-"x"}y"

# Range#cover? に Range を渡す（include?・=== は要素として比べる）
p (1..5).cover?(2..4)
p (1..5).cover?(0..4)
p (1..5).cover?(2...6)
p (1...5).cover?(2..5)
p (1...5).cover?(2..4)
p (1..5).cover?(3..2)
p (1..5).include?(2..4)
p((1..5) === (2..4))
