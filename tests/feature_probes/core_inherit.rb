class A
  def f; 1; end
end
class B < A
  def g; f + 1; end
end
puts B.new.g
