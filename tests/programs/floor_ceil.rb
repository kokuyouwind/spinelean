# 段階13（Float の floor(n) / ceil(n)）の目標プログラム: 小数点以下 n 桁での切り捨て・切り上げ、値を挟む区間、金額の切り上げ。
# 定理は lean/SpinelSem/FloorCeilExamples.lean。
def floor_to(x, n)
  x.floor(n)
end

def ceil_to(x, n)
  x.ceil(n)
end

def bracket(x, n)
  "#{x.floor(n)} <= #{x} <= #{x.ceil(n)}"
end

def total_ceil(price, qty)
  (price * qty).ceil(2)
end

puts floor_to(4.35, 2)
puts ceil_to(1.234, 2)
puts floor_to(-0.001, 2)
puts ceil_to(-0.04, 1)
puts bracket(3.14159, 3)
puts bracket(-2.5, 1)
puts total_ceil(0.1, 3)
puts total_ceil(19.99, 7)
