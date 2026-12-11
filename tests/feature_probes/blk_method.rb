def f(x); x * 10; end
m = method(:f)
puts m.call(2)
