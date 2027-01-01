# String でない区切りの join（docs/decisions/2027-01-01-object-show-order-keys.md）
def line(xs, sep)
  xs.join(sep)
rescue TypeError => e
  e.message
end

puts line([1, 2], "-")
puts line([1, 2], 3)
puts line(%w[a b], [1])
