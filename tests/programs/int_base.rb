# Integer#to_s(base) と String#to_i(base) を spinelean の Ruby で書いたもの（実証: to_s と to_i の往復。docs/roadmap.md の L0）。
# Spinel では C で書かれている（lib/sp_cold.c・lib/sp_core.c）。それを Ruby で書き直した版で、写したものではない。
# 組み込みクラスを開く形（class Integer; def to_s(base) ...）は L1 なので、受け手を第1引数にした関数にしている。
# 仕様: lean/SpinelSem/Specs/IntBase.lean
# - int_to_s(n, base) は base の数字（0-9a-z）だけで、先頭に 0 がない（n = 0 なら "0"、負なら "-" のあと）
# - str_to_i(int_to_s(n, base), base) == n（2 <= base <= 36。Spinel モードでは -int64Max <= n <= int64Max）
# - str_to_i(s, base) は組み込みの String#to_i(base) と同じ読み方（先頭の空白・符号・数字の間の _ を1つ）。
#   ただし 0x・0b・0o・0d の接頭辞は読まない（組み込みは base が 16・2・8・10 のとき読み飛ばす）
# base が 2〜36 でないとき、組み込みは ArgumentError だが、ここでは確かめない（raise は L1）。

def digit_char(d)
  "0123456789abcdefghijklmnopqrstuvwxyz"[d]
end

# 数字1文字の値（数字でなければ 36。どの base でも数字にならない）
def digit_value(c)
  o = c.ord
  if o >= 48 && o <= 57
    o - 48
  elsif o >= 97 && o <= 122
    o - 87
  elsif o >= 65 && o <= 90
    o - 55
  else
    36
  end
end

def nat_to_s(n, base)
  if n < base
    digit_char(n)
  else
    nat_to_s(n / base, base) + digit_char(n % base)
  end
end

def int_to_s(n, base)
  if n < 0
    "-" + nat_to_s(-n, base)
  else
    nat_to_s(n, base)
  end
end

# String#to_i が読み飛ばす空白（C の isspace）
def space?(c)
  c == " " || c == "\t" || c == "\n" || c == "\v" || c == "\f" || c == "\r"
end

# s[i] から空白を読み飛ばした位置
def skip_spaces(s, i)
  while i < s.length && space?(s[i])
    i += 1
  end
  i
end

# s[i] から始まる数字の並びの値（数字の間の _ は1つだけ読み飛ばす。1文字目が数字でなければ 0）
def read_digits(s, i, base)
  v = 0
  if i < s.length && digit_value(s[i]) < base
    while i < s.length
      d = digit_value(s[i])
      if d < base
        v = v * base + d
        i += 1
      elsif s[i] == "_" && i + 1 < s.length && digit_value(s[i + 1]) < base
        i += 1
      else
        break
      end
    end
  end
  v
end

def str_to_i(s, base)
  i = skip_spaces(s, 0)
  neg = false
  if i < s.length && (s[i] == "-" || s[i] == "+")
    neg = s[i] == "-"
    i += 1
  end
  v = read_digits(s, i, base)
  if neg
    -v
  else
    v
  end
end

def roundtrip(n, base)
  str_to_i(int_to_s(n, base), base)
end

puts int_to_s(255, 16)
puts int_to_s(-10, 2)
puts int_to_s(0, 7)
puts int_to_s(9223372036854775807, 36)
puts str_to_i("ff", 16)
puts str_to_i("  -1_010z", 2)
puts str_to_i("Zz", 36)
puts str_to_i("1__2", 10)
puts str_to_i("+_1", 10)
puts roundtrip(-9223372036854775807, 2)
puts roundtrip(123456789, 36)
