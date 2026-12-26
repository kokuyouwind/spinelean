# 15 桁から先の round・floor・ceil（docs/decisions/2026-12-26-numeric-methods.md）
[0.1 + 0.2, 10.6, -1.005, 123.456, 0.25, 1.0e20, -0.0].each do |x|
  [14, 15, 16, 17, 18, 22, 30].each { |n| p [x.round(n), x.floor(n), x.ceil(n)] }
end
