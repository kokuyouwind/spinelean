def gcd(a, b)
  if b == 0
    a
  else
    gcd(b, a % b)
  end
end

puts gcd(48, 18)
puts gcd(1071, 462)
