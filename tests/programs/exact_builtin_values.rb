# 組み込みのメソッドの値のうち、意味論が CRuby と違っていたか、決めていなかったもの（docs/decisions/2026-12-25-argument-errors.md）

def report
  p(yield)
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end

# 値を2つ渡す Enumerator のパターンは、2つをまとめた配列に当てる
p [1, 2].each_with_index.any?([2, 1])
p [1, 2].each_with_index.all?(Array)
p [1, 2].each_with_index.none?([2, 1])
p [1, 2].each_with_index.one?([2, 1])
p [3, 4].each.with_index(1).any?([4, 2])
p [3, 4].each_with_object(0).any?([4, 0])
p [3, 4].map.with_index.any?([4, 1])
p({ a: 1 }.each_with_index.any?([[:a, 1], 0]))
p [1, 2].each_with_index.any?(Integer)
p [1, 2].each.any?(2)

# Marshal は ASCII だけの ASCII-8BIT の String も ASCII-8BIT で読み戻す
p Marshal.load(Marshal.dump(["\x12a".b]))
p Marshal.load(Marshal.dump("a".b)).encoding
p Marshal.load(Marshal.dump({ "a".b => 1 }))["a"]

# %f は整数を Float にせず、そのままの桁を出す
puts format("%.1f", 9007199254740993)
puts format("%f", 9223372036854775807)
puts format("%+.0f|%020.1f|%-20.1f|", 9007199254740993, -9007199254740993, 9007199254740993)
puts format("%.2f", 5)

# 大きい整数の fdiv は、最大公約数で割ってから Float にする
p 9223372036854775800.fdiv(8)
p (2**61 + 7).fdiv(7)
p (2**54 + 1).fdiv(3.0)
p (2**54).fdiv(0)
p 1.fdiv(2**52)

# Integer でない端までの upto・downto
1.upto(2.5) { |i| p i }
3.downto(1.0) { |i| p i }
p(1.upto(0.5) { |i| p i })
report { 1.upto("a") { |i| p i } }
report { 1.downto(nil) { |i| p i } }

# 比べられない値の混ざった配列
report { [1, nil].max }
report { [nil, 1].max }
report { [1.5, 2, true].min }
p [nil, nil].max
p [nil].min
report { [1, nil].sort }
report { [true, 1].sort }

# Float を返すブロックの sort
p([2, 1, 3].sort { |a, b| (a <=> b) * 1.0 })
p([3, 1, 2].sort { |a, b| (b - a) / 2.0 })

# zip の Range と Hash
p [1, 2, 3].zip(4..5)
p [1, 2].zip(4.., "a".."c")
p [1, 2].zip({ a: 1, b: 2 })
p (1..3).zip(4..6)
p [].zip(1..2)
(1..2).zip(3..4) { |pair| p pair }

# 整数でない桁数
p 7.round(1.5)
p 15.round(-1.5)
p 1234.floor(-2.9)
report { 7.floor(Float::NAN) }
report { 7.ceil(Float::INFINITY) }
report { 2.5.floor(-Float::INFINITY) }

# tr! が書き換えたかどうか（逆斜線のある集合）
s = +"-"
p s.tr!("\\-a", "x"), s
s = +"-b"
p s.tr_s!("\\-a", "x"), s
s = +"b"
p s.tr!("\\-a", "x"), s

# 引数とブロックを受け取る自作の to_set
class Bag
  def to_set(x)
    yield x
  end
end
p Bag.new.to_set(1) { |x| x + 1 }

# 終わった後の $~ は、書き換えた後の中身から探し直したもの
def last_scan
  s = +"a1b2"
  r = []
  s.scan(/\d/) { |m| r << m; s[3] = "z" }
  p r, $~[0], s
  s = +"a1b2"
  s.scan(/\d/) { s[1] = "9" }
  p $~[0], $~.pre_match, s
end
last_scan

# 正しくない UTF-8 の文字列に、文字の集合を渡す
report { "\xffab".lstrip("a") }
report { "ab\xff".lstrip("a") }
report { "aa\xffb".lstrip("a") }
report { "a\xff".lstrip("^b") }
report { "ab\xff".rstrip("a") }
report { "ab\xff".strip("a") }
report { "\xffab".strip("b") }
report { "\xffab".strip("c-a") }
report { "\xffab".count("c-a") }
report { "\xffab".tr("a", "c-a") }
