# バイト列の String から見つけた String の引数は、受け手ではなく引数のエンコーディングで返る
# （unicode_normalize は、UTF-8 なら通り、ASCII-8BIT なら例外）
s = "\xFFaba".b
p s["a"].unicode_normalize
p s.slice("b").unicode_normalize
p s.slice!("a").unicode_normalize
p s
p s.partition("b")[1].unicode_normalize
p s.rpartition("a")[1].unicode_normalize
p s.partition("q")
p s.rpartition("\xFF".b)

[-> { s["b".b] }, -> { s[1] }, -> { s.slice!(1..1) }, -> { s.partition("a")[2] }].each do |f|
  p f.call.unicode_normalize
rescue Encoding::CompatibilityError => e
  p e.message
end
