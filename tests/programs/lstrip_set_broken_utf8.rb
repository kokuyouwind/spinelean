# 壊れた UTF-8 の String の lstrip・strip に文字の集合を渡した形と、ASCII だけの Symbol の :turkic
def try = (yield).inspect rescue "#{$!.class}: #{$!.message}"

s = "  \xFFa  "
puts try { s.lstrip }
puts try { s.lstrip(" ") }
puts try { s.strip(" ") }
puts try { "aa\xFFb".lstrip("a") }
puts try { "\xE3\x81".lstrip("b") }
puts try { "\xFFa".lstrip("^b") }
puts try { "\xFFa".lstrip("") }
puts try { "ab\xFF".lstrip(" ") }
puts try { "ab\xFF".lstrip("a", "a-c") }

puts :iI.upcase(:turkic).inspect, :iI.downcase(:turkic).inspect
puts :iI.swapcase(:turkic).inspect, :iI.capitalize(:turkic).inspect
puts :"éi".upcase(:turkic).inspect, "iI".upcase(:turkic)
opt = :turkic
puts "xyz".to_sym.to_s.upcase(opt)
