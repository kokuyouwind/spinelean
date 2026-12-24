# 正規表現まわりの、書き換えて読む形（docs/decisions/2026-12-25-regexp-forms.md）

def group_digits(text)
  text.gsub(/(\d)(?=(\d{3})+$)/) { "#{$1}_" }
end

def last_group(line)
  return "none" unless line =~ /^(\w+)(?:=(\w+))?$/

  "#$+ of #{Regexp.last_match(-2).inspect}"
end

# 見出しを取り除き、残りと一緒に返す
def take_header(line)
  rest = line.dup
  name = rest.slice!(/\A\[(\w+)\] ?/, 1)
  [name, $~ && $~[0], rest]
end

def keep_match(line)
  "k1" =~ /k(\d)/
  saved = $~
  line =~ /z(.)/
  inner = $1
  $~ = saved
  [inner, $1]
end

def replace_first(line, word)
  t = line.dup
  new = (t[/(\d+)/] = word)
  [t, $1, new]
rescue IndexError => e
  [e.message, $~]
end

def kind(x)
  return "pattern #{x.source}" if x.is_a?(Regexp)

  x.is_a?(MatchData) ? "match #{x[0]}" : "other"
end

p group_digits("1234567"), group_digits("12")
p last_group("a=b"), last_group("a"), last_group("?")
p take_header("[info] ready"), take_header("ready")
p keep_match("xzy"), keep_match("a")
p replace_first("a12b3", "X"), replace_first("ab", "X")
p kind(/a+/), kind("xaay".match(/a+/)), kind("a")

"ok" =~ /k/
p "a-b".byteindex(/(b)/, 1), $1
p "a-b".byterindex(/(a|b)/, 2), $1
begin
  "aéb".byteindex(/b/, 2)
rescue IndexError => e
  puts e.message
end
begin
  $~ = 3
rescue TypeError => e
  puts e.message
end

[1, 2].each { |n| p "a1b2" =~ /[ab]#{n}/o }
p Regexp.union(/a/i, "b.c"), Regexp.union(/a/i), Regexp.union([]), Regexp.try_convert("a")
begin
  Regexp.union(:a, "b")
rescue TypeError => e
  puts e.message
end
begin
  raise RegexpError, "bad pattern"
rescue RegexpError => e
  puts e.message
end
