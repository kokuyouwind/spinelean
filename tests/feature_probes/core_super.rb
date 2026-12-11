class A
  def f(x); x + 1; end
end
class B < A
  def f(x); super(x) * 2; end
end
puts B.new.f(3)
