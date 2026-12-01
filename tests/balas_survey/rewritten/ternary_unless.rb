def sign(n)
  n > 0 ? 1 : (n < 0 ? -1 : 0)
end
def check(n)
  return "zero" if n == 0
  unless n % 2 == 0
    return "odd"
  end
  "even"
end
puts sign(-5)
puts check(0)
puts check(3)
puts check(4)
