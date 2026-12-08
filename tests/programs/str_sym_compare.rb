# String の < <= > >= と、Symbol の比較・Symbol の配列の sort・min・max、String の Range の count(x)（docs/decisions/2026-12-08-str-sym-compare.md）

def older(a, b)
  if a < b
    a
  else
    b
  end
end

puts older("banana", "apple")
puts "abc" < "abd"
puts "abc" <= "abc"
puts "b" > "abc"
puts "ab" >= "abc"
puts "" < "a"

w = +"kiwi"
puts w < "lime"
puts "fig" > w
w << "s"
puts w >= "kiwis"

begin
  puts "a" < 1
rescue ArgumentError => e
  puts e.message
end

puts :apple < :banana
puts :b >= :a

syms = [:pear, :apple, :fig, :apple]
p syms.sort
p syms.min
p syms.max
p syms
p [].sort
p({ c: 1, a: 2, b: 3 }.keys.sort)

# Symbol と Symbol でない値の比較の ArgumentError は、Spinel がメッセージを「comparison of String with ...」にするので
# spinel_bug_symbol_cmperr.rb に分けた

p(("a".."e").count { |c| c < "c" })
p(("a".."e").count("b"))
p(("a".."e").count(:b))
p(("a"..."c").count("c"))
