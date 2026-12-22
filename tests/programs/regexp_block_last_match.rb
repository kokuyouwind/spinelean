# gsub・sub・scan のブロックで `$~`・`$1` を読む（docs/decisions/2026-12-22-string-block-more.md）。スコープごとにメソッドに分ける

# "snake_case" を "snakeCase" にする
def camelize(s)
  s.gsub(/_([a-z])/) { $1.upcase }
end

p camelize("snake_case_name"), camelize("plain")

def swap_pairs(s)
  r = s.gsub(/(\w)(\w)/) { |m| $2 + $1 }
  # 終わったあとの $~ は最後に当たったもの
  p $~
  r
end

p swap_pairs("abcde")

def first_vowel(s)
  s.sub(/[aeiou]/) { |m| "[#{m}@#{$~.begin(0)}]" }
end

p first_vowel("hello"), first_vowel("xyz")

def bang(s)
  s.gsub!(/(\d)(\d)?/) { ($1.to_i + $2.to_i).to_s }
  s
end

p bang(+"12-3-45")

def pairs(s)
  s.scan(/(\w)=(\d)/) { |k, v| puts "#{k}: #{v} (#{$~[0]})" }
end

p pairs("a=1,b=2")

# scan のブロックの引数: 1つなら組の配列、2つ以上なら分ける
"a=1,b=2".scan(/(\w)=(\d)/) { |a| p a }
"a=1,b=2".scan(/(\w)=(\d)/) { |a, b| p [b, a] }
"a=1,b=2".scan(/(\d)/) { |(d)| p d }
"a=1,b=2".scan(/\d/) { |a, b| p a, b }
