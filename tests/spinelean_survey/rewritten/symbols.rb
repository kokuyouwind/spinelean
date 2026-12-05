def color_code(c)
  case c
  when "red" then 1
  when "green" then 2
  else 0
  end
end
puts color_code("red")
puts color_code("blue")
