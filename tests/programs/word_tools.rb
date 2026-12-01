# 段階34 の目標プログラム: split・upcase・downcase・reverse・even?・<<・join などのよく使う組み込みメソッド。
# docs/decisions/2026-12-01-common-builtins.md。仕様は lean/SpinelSem/Specs/WordTools.lean
def palindrome?(s)
  t = s.downcase
  t == t.reverse
end

def parity(n)
  if n.even?
    "even"
  else
    "odd"
  end
end

def count_words(text)
  text.split.length
end

def acronym(text)
  out = ""
  text.split.each do |w|
    out = out + w[0].upcase
  end
  out
end

def evens(xs)
  out = []
  xs.each do |x|
    out << x if x.even?
  end
  out
end

puts palindrome?("Racecar")
puts palindrome?("hello")
puts parity(10)
puts parity(-3)
puts count_words("the quick  brown fox")
puts acronym("portable network graphics")
p evens([3, 8, 5, 2, 6])
words = "b a c".split(" ")
words << "d"
puts words.reverse.join(",")
puts words.include?("c")
puts "-" * 5
