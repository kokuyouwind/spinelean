# ブロックをとる String のメソッド（each_byte・each_line・gsub のブロック）で書いたメソッドと、その仕様。
# docs/decisions/2026-12-12-string-blocks.md

# 文字の番号の和
def byte_sum(s)
  t = 0
  s.each_byte { |b| t += b }
  t
end

# 行の数
def line_count(s)
  n = 0
  s.each_line { |l| n += 1 }
  n
end

# 見つけた t を "[" と "]" で囲む
def bracket(s, t)
  s.gsub(t) { |m| "[" + m + "]" }
end

p byte_sum("abc")
p byte_sum("hello") % 65536 == "hello".sum
p line_count("a\nb\n\nc")
p line_count("")
p bracket("hello", "l")
p bracket("hello", "l") == "hello".gsub("l", "[l]")
p bracket("ab", "")
