# Range#=== と include? に Integer でない値を渡す（段階11）: Float は正確に比べ、数でない値は false
def t(x)
  case x
  when 1..5 then "in"
  else "out"
  end
end
puts t(2.5)
puts t(5.0)
puts t(5.5)
puts t(0.0 / 0.0)
puts t(nil)
puts t("a")
puts t(true)
puts (1..5).include?(2.5)
puts (1...5).include?(4.99)
puts (1...5).include?(5.0)
puts (1..5).include?(nil)
puts (1..5).cover?("a")
puts (1..5) === false
