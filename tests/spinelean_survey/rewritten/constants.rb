def limit
  10
end
def under_limit?(x)
  x < limit
end
puts under_limit?(3)
puts under_limit?(30)
