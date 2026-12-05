# エラトステネスのふるい（段階22: bin/spinelean add で定理の対象にした例）
def sieve(n)
  is_prime = []
  i = 0
  while i <= n
    is_prime.push(i >= 2)
    i += 1
  end
  p = 2
  while p * p <= n
    if is_prime[p]
      m = p * p
      while m <= n
        is_prime[m] = false
        m += p
      end
    end
    p += 1
  end
  primes = []
  is_prime.each_with_index do |b, k|
    primes.push(k) if b
  end
  primes
end

def twin_pairs(ps)
  count = 0
  ps.each_with_index do |x, k|
    count += 1 if k + 1 < ps.size && ps[k + 1] - x == 2
  end
  count
end

ps = sieve(50)
puts ps.to_s
puts "#{ps.size} primes, #{twin_pairs(ps)} twin pairs"
puts ps.select { |x| x % 4 == 1 }.sum
puts sieve(1).to_s
