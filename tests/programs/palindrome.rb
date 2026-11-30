# 文字列を逆にして回文か判定する（BalasRuby 段階2の目標プログラム。String#[] と length と while）
def reverse(s)
  r = ""
  i = s.length - 1
  while i >= 0
    r = r + s[i]
    i = i - 1
  end
  r
end

def palindrome?(s)
  s == reverse(s)
end

puts reverse("BalasRuby")
puts reverse("")
puts palindrome?("level")
puts palindrome?("spinel")
