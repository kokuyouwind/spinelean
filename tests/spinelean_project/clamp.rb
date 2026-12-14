# x を lo..hi の範囲に収める
def clamp(x, lo, hi)
  if x < lo
    lo
  elsif x > hi
    hi
  else
    x
  end
end

puts clamp(5, 0, 10)
puts clamp(-3, 0, 10)
puts clamp(42, 0, 10)
