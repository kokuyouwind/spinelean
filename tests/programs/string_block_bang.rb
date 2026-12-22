# 書き換えできる String のブロックつきの gsub!・sub!・gsub・sub・scan・split・unpack（docs/decisions/2026-12-22-string-block-more.md）

# 書き換えた String そのものを返す。当たらなければ nil
x = +"hello"
y = x.gsub!("l") { |m| m.upcase }
p x, y
y << "!"
p x
p x.gsub!("q") { "never" }
p x.sub!("h") { nil }
p x.sub!(/e/) { :sym }
p x.gsub!(/[LO]/) { |m| m.ord.to_s + "." }
p x

# ブロックの値は呼ぶたびに文字列にする（後で書き換えても、返したときの中身）
buf = +""
p "hello".gsub("l") { buf << "x" }
buf = +""
z = +"abcabc"
p z.gsub!(/[bc]/) { buf << "-" }

# 書き換えないメソッドは受け手をそのままにする
w = +"a,b;c"
p w.gsub(/[,;]/) { |m| "<" + m + ">" }
p w.split(",") { |v| p v }
p w.scan(/[a-c]/) { |v| p v }
p w.scan("b") { |v| p v }
p w.unpack("a1 x a1") { |v| p v }
p w

# 例外で抜けたら書き換えない（break は string_block_break_spinel_bugs.rb）。そのあとは書き換えられる
v = +"hello"
begin
  v.gsub!("l") { raise "boom" }
rescue => e
  p e.message
end
p v
v << "!"
p v

# ブロックの中で長さを変えると RuntimeError（CRuby の str_mod_check）。書き換えた分は残る
begin
  v.gsub!("l") { v << "?"; "x" }
rescue RuntimeError => e
  p e.message, v
end
begin
  v.scan("l") { |m| v << m }
rescue RuntimeError => e
  p e.message, v
end

# 中で同じ String を読むのはよい
u = +"abab"
p u.gsub!("a") { |m| u.gsub("b") { "c" }.size.to_s + m }
