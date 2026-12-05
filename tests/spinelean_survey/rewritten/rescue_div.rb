def safe_div(a, b)
  if b == 0
    0
  else
    a / b
  end
end
puts safe_div(10, 2)
puts safe_div(1, 0)
