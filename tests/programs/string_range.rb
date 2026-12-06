# 段階118: String の Range と String#succ・upto（CRuby 4.0.4 の rb_str_upto_each・str_succ・range_min・range_max・r_cover_p）
p "az".succ, "zz".succ, "a9".succ, "Zz".succ, "a-9".succ, "1.9".succ, "-9".succ, "".succ, "**".succ, "a~".succ
p "b".next, "Az".next, "zz99".succ, "a.z".succ
p ("a".."e").to_a
p ("a"..."e").to_a
p ("aa".."ad").to_a
p ("9".."11").to_a, ("08".."11").to_a, ("1"..."3").to_a, ("1".."010").to_a
p ("y".."ab").to_a, ("az".."b").to_a, ("b".."a").to_a, ("a"..."a").to_a
p ("".."a").to_a, ("".."").to_a, ("-1".."3").to_a
p ("A".."c").to_a.size, ("a".."zz").to_a.size
letters = ""
("a".."e").each { |c| letters += c }
puts letters
n = 0
("a".."zz").each { |s| n += 1 }
p n
r = ("a".."e").each { |c| break c if c == "c" }
p r
p ("a".."e").each { |c| c }
p ("a"..).first(3), ("8"..).first(4)
p ("a".."e").first, ("a".."e").last, ("a".."e").first(2), ("a".."e").last(2)
p ("a".."e").begin, ("a".."e").end, ("a"...).end, (.."e").begin, ("a"..."e").exclude_end?
p ("a".."e").min, ("a".."e").max, ("a"..."e").max, ("a"..."e").min, ("e".."a").min, ("e".."a").max
p ("9"..."11").max, ("9".."11").min, ("9".."11").max
p ("a"..).min, (.."c").max
p ("a".."e").to_s, ("a".."e").inspect, ("a"..).inspect, (.."a").to_s
p ("a".."e") == ("a".."e"), ("a".."e") == ("a"..."e"), ("a".."e") == (1..2)
p ("a".."z").cover?("m"), ("a".."z").cover?("mm"), ("a"..."z").cover?("z"), ("a".."z") === "Z", ("a".."e") === 3
p (.."c").cover?("b"), ("c"..).cover?("b"), ("c"..) === "cc"
r = "a".."c"
p r.include?("bb"), r.member?("bb"), r.cover?("bb"), r === "bb"
p r.include?("b"), r.include?(""), ("a"..."c").include?("c"), r.include?(nil), r.include?(3)
p ("aa".."cc").include?("b"), ("aa".."cc").include?("bz")
p ("1".."10").include?("5"), ("1"..."10").include?("10")
p ("a".."e").size, ("a".."e").count
p ("a".."e").map { |c| c + c }
p ("a".."e").each_with_index.to_a
p ("a".."e").each_slice(2).to_a
p ("a".."e").reverse_each.to_a
acc = []
("a".."e").reverse_each { |c| acc << c }
p acc
p ("a".."e").inject { |s, c| s + c }
p ("a".."e").count { |c| c == "b" }
z = []
q = "a".upto("c") { |s| z << s }
p z, q
w = []
"9".upto("11") { |s| w << s }
p w
x = []
"a".upto("d", true) { |s| x << s }
p x
"x".upto("zz") do |s|
  break if s == "ab"
  print s, ","
end
puts
def label(c)
  case c
  when "a".."m" then "low"
  when "n"... then "high"
  else "other"
  end
end
p label("c"), label("m"), label("n"), label("cat"), label(""), label("Z")
def label_excl(c)
  case c
  when ..."d" then "early"
  when "a"..."m" then "mid"
  else "late"
  end
end
p label_excl("c"), label_excl("d"), label_excl("lz"), label_excl("m")
begin
  ("a"..).include?("b")
rescue TypeError => e
  p e.message
end
begin
  ("a"..).max
rescue RangeError => e
  p e.message
end
begin
  (.."c").min
rescue RangeError => e
  p e.message
end
begin
  (.."c").each { |c| p c }
rescue TypeError => e
  p e.message
end
