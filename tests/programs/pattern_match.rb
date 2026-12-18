# case/in・in・=> のパターンマッチ（docs/decisions/2026-12-18-pattern-matching.md）
def kind(v)
  case v
  in Integer => n if n > 100 then "big #{n}"
  in Integer | Float then "num"
  in "x" then "x"
  in :sym then "sym"
  in nil then "nil"
  in true | false then "bool"
  in 1..5 then "never"
  in [] then "empty"
  in [1, x] then "pair #{x}"
  in [Integer => a, *rest] then "arr #{a} #{rest.inspect}"
  in [*, 9, *post] then "find #{post.inspect}"
  in {name: String => nm, age:} then "person #{nm} #{age}"
  in {k: 1, **nil} then "k only"
  in {} then "emptyh"
  else "other"
  end
end

p kind(3)
p kind(300)
p kind(1.5)
p kind("x")
p kind(:sym)
p kind(nil)
p kind(true)
p kind([])
p kind([1, 2])
p kind([7, 8, 9])
p kind(["a", 9, 3])
p kind({name: "bob", age: 3})
p kind({k: 1})
p kind({k: 1, z: 2})
p kind({})
p kind({q: 1})

# 範囲・ガード（unless）・入れ子・前後の要素
def grade(score)
  case score
  in 90.. then "A"
  in 70...90 then "B"
  in Integer unless score < 0 then "C"
  else "?"
  end
end
p grade(95)
p grade(70)
p grade(3)
p grade(-1)

def ends(a)
  case a
  in [first, *, last] then [first, last]
  in [[x, y], *] then x + y
  end
end
p ends([1, 2, 3, 4])
p ends([[3, 4]])

# 固定する ^x・^(e)
x = 5
case 5
in ^x then puts "pin"
end
case 6
in ^(x + 1) then puts "pin expr"
end

# 述語の in と右向きの代入 =>
p((1 in Integer))
p(("a" in Integer))
p(([1, [2, 3]] in [_, [_, 3]]))
{a: 1, b: {c: [4, 5]}} => {b: {c: [_, last]}}
p last
config = {db: {user: "admin", port: 5432}}
config => {db: {user:}}
p user

# 合わないときの例外（パターンが1つだけの形は理由をメッセージに入れる）
def try
  yield
rescue NoMatchingPatternKeyError => e
  puts "KeyError: #{e.message}"
rescue NoMatchingPatternError => e
  puts "Error: #{e.message}"
end
try { case 7; in String then 1; in Float then 2; end }
try { case 7; in String; end }
try { 7 => String }
try { 7 => 1..3 }
try { 7 => nil }
try { [1, 2] => [a] }
try { [1, 2] => [a, b, c, *r] }
try { [1, 2] => [1, 3] }
try { 5 => [a] }
try { 5 => {a:} }
try { {a: 1} => {a: 2} }
try { {a: 1, b: 2} => {a:, **nil} }
try { {a: 1} => {} }
try { [1, 2] => [*, 3, *] }
try { 7 => String | Float }
try { case 7; in Integer => x if x > 10; end }
try { case 7; in Integer => x unless x < 10; end }
try { 7 => 8 => z }
try { {a: {b: 1}} => {a: {b: String}} }
try { {a: {b: 1}} => {a: {c:}} }
try { case {a: 1}; in {b:} then 1; in {c:} then 2; end }
try { [[1]] => [[String]] }
y = 4
try { 7 => ^y }
try { [1, [2]] => [_, [x, y2]] }

# 繰り返しの中のパターンマッチ
[[:circle, 2], [:rect, 3, 4], [:tri, 1]].each do |shape|
  area = case shape
         in [:circle, r] then 3 * r * r
         in [:rect, w, h] then w * h
         else 0
         end
  puts "#{shape[0]}: #{area}"
end

# 自分で定義した deconstruct_keys・Struct の deconstruct・正規表現
class Vec
  attr_reader :x, :y
  def initialize(x, y)
    @x = x
    @y = y
  end

  def deconstruct_keys(keys)
    {x: @x, y: @y}
  end
end
Pair = Struct.new(:l, :r)
def describe(v)
  case v
  in Vec(x: 0, y:) then "on y axis at #{y}"
  in Vec(x:, y:) if x == y then "diagonal #{x}"
  in Vec then "vec"
  in Pair[l, Integer => r] then "pair #{l} #{r}"
  in /\Ah/ then "h-word"
  in String then "str"
  end
end
p describe(Vec.new(0, 3))
p describe(Vec.new(2, 2))
p describe(Vec.new(1, 2))
p describe(Pair.new("a", 1))
p describe("hello")
p describe("bye")

# find のパターンの前後の束縛・継承した deconstruct
case [1, 2, 3, 4, 5]
in [*pre, 3, *post] then p [pre, post]
end
class Box
  def initialize(v)
    @v = v
  end

  def deconstruct
    @v
  end
end

class BigBox < Box
end
case BigBox.new([1, 2])
in [a, b] then p a + b
end
p((Box.new([]) in []))
p((3 in Box))
case [1, [2, 3], {k: [4]}]
in [Integer => i, [_, j], {k: [l]}] then p i + j + l
end
r = case 4
    in 0 | 1 | 2 then :small
    in Integer | Float => num if num.zero? then :zero
    in Integer => num then num * 2
    end
p r
# deconstruct_keys に渡すキー（キーがあって残りのないときだけ配列、`**r`・`**nil`・`{}` は nil）
class Keys
  def deconstruct_keys(k)
    p k
    {a: 1, b: 2}
  end
end
p((Keys.new in {a: 1, **nil}))
p((Keys.new in {}))
p((Keys.new in {a: 1}))
p((Keys.new in {a: 1, **r}))
