# Proc と、その写しを続けて呼ぶメソッドの仕様の題材
def quadruple(x)
  double = proc { |a| a * 2 }
  copy = double.dup
  return 0 if copy.equal?(double)

  copy.call(double.call(x))
end

p quadruple(5), quadruple(-3)
