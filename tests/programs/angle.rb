# 段階9（Float の % と round(n)）の目標プログラム: 角度の正規化・2つの角度の差・小数点以下 n 桁の表示。
# 定理は lean/SpinelSem/FloatModExamples.lean。
def normalize_deg(a)
  a % 360.0
end

def angle_diff(a, b)
  d = (b - a) % 360.0
  if d > 180.0
    d - 360.0
  else
    d
  end
end

def show_fixed(x, n)
  "#{x.round(n)}"
end

puts normalize_deg(370.0)
puts normalize_deg(-30.5)
puts normalize_deg(-1.0e-14)
puts normalize_deg(-720.0)
puts angle_diff(350.0, 10.0)
puts angle_diff(10.0, 350.0)
puts angle_diff(0.1, 180.1)
puts show_fixed(3.14159, 2)
puts show_fixed(1.005, 2)
puts show_fixed(normalize_deg(-30.25), 1)
puts show_fixed(1.0e-20, 3)
