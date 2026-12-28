# String と Symbol の、残っていたメソッドと引数の形（docs/decisions/2026-12-28-string-symbol-rest.md）
def show(v)
  case v
  when String then puts "#{v.inspect} #{v.encoding unless v.ascii_only?}"
  else p v
  end
end

def tried
  show(yield)
rescue StandardError => e
  puts e.class, e.message
end

# エンコーディングの変換
tried { "é".b.encode("UTF-8") }
tried { "aé".encode("BINARY") }
tried { "abc".b.encode("UTF-8") }
tried { "\xFF".encode("US-ASCII") }
tried { "é".dup.force_encoding(Encoding::BINARY) }
tried { "é".b.ljust(4, "é") }

# バイト列の String の書き換え
b = "ab".b
b[0] = "é"
show b
b.insert(-2, "日")
show b
show b.slice!(1..)
show b
c = "\xFF\xFE".b
c[1, 1] = "z"
show c
tried { c[0] = "é" }
tried { c[9] = "q" }
show c.succ
f = "\xFF".b.freeze
tried { f[0] = "a" }
tried { f.concat("a") }

# 組み込みの値を渡す形
def parts(s, sep, n) = [s.split(sep), s.split(sep, n)]
p parts("a  b\tc", nil, 2), parts("a.b.c", ".", 1)
tried { "a b".split(:a, 2) }
tried { "a b".lines(3) }
p "".lines(3)
p "abc".match("a.").to_a, "a b".match(" ").regexp, "axb.".match(".", 2).to_a
p "héé".index("é", 1.9), "héé".byteindex(/é/, 3), "abc".rindex("c", -1)
p "é".to_i, "0d12".to_i(0), "1e3".to_r, "1_0e2x".to_c, "é".sum
p "%05d" % 3, ["a", 1].join(nil)

# 比べ方と、比べられないときの例外の文
def between(x, a, b) = x.between?(a, b)
p between(:b, :a, :c), :b.clamp(:c, :d), "b".clamp(nil, "a")
tried { between(:b, :a, "c") }
tried { between("a", :"b c", "c") }
p :abc.match?("b", 2), :"a.b".match?(".")

# 凍結と引数の例外の順
s = "abc".freeze
tried { s.insert(9, "x") }
tried { s.replace(1) }
tried { s.replace }
tried { s.prepend("x", "y") }
