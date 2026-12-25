# while の中で増える変数は、Spinel が Bignum の型にする。CRuby と同じく多倍長になり、rescue に入らない
def big(n)
  x = 1
  i = 0
  while i < n
    x = x * 1000
    i += 1
  end
  x
end

begin
  puts big(30) > 0
rescue RangeError => e
  puts e.message
end
