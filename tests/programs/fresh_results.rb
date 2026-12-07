# 組み込みのメソッドが返す新しい String を書き換える（docs/decisions/2026-12-08-fresh-results.md）

class Label
  def initialize(name)
    @name = name
  end

  # 戻り値の計算した文字列は、呼んだ側で書き換えられる
  def tag = @name + ":"

  def plain = @name
end

words = "red green blue".split(" ")
words.each { |w| w << "!" }
p words

cs = "ab".chars
cs.each { |ch| ch.upcase! }
p cs

n = 42.to_s
n << "nd"
puts n

up = "abc".upcase
up.insert(1, "-")
puts up

ids = []
3.times { |i| ids << i.to_s }
ids[0] << "x"
p ids

counts = {}
"a b a".split(" ").each { |w| counts[w] = (counts[w] || 0) + 1 }
p counts

name = +"ruby"
label = Label.new(name)
t = label.tag
t << " lang"
puts t
puts name
s = label.plain
s << "!"
puts name
