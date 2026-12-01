# 段階34: String の reverse・upcase・downcase・split・chars・empty?・include?・ord。docs/decisions/2026-12-01-common-builtins.md
def words(s)
  s.split
end

puts "abc".reverse
puts "".reverse.length
puts "Hello, World 42!".upcase
puts "Hello, World 42!".downcase
p words("  the cat  and\tthe\nhat ")
p "  the cat  and ".split(" ")
p "a,b,,c,,".split(",")
p ",a".split(",")
p "".split(",")
p "".split
p "   ".split
p "abc".split("")
p " a b ".split("")
p "a--b--c----".split("--")
p "a\vb\fc\rd".split
p "aaa".split("aa")
p "abc".chars
p "".chars
puts "".empty?
puts "a".empty?
puts "hello".include?("ell")
puts "hello".include?("")
puts "hello".include?("lo!")
puts "".include?("")
puts "A".ord
puts "abc".ord
puts " ".ord
xs = "x y z".split(" ")
xs << "w"
puts xs.join("+")
puts "Ab".reverse.downcase.upcase
puts "ab" * 3
p "ab" * 0
p "" * 5
puts ("-" * 10).length
