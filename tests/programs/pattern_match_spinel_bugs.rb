# パターンマッチで CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-18-pattern-matching.md
# Spinel は同じ名前を `*rest` と `**rest` に使うと Hash の残りを nil にする、合わなかったパターンの途中までの束縛を残さない、
# `^(e)` が合わないときのメッセージに理由を入れない、case/in の枝ごとに deconstruct を呼び直す
def rest_of(v)
  case v
  in [1, *rest] then rest
  in {k: 1, **rest} then rest
  end
end
p rest_of([1, 2])
p rest_of({k: 1, z: 2})

case [1, 2]
in [q, 3] then p :no
else p q
end

begin
  7 => ^(3 + 3)
rescue NoMatchingPatternError => e
  puts e.message
end

class Pt
  def initialize(x, y)
    @x = x
    @y = y
  end

  def deconstruct
    puts "deconstruct"
    [@x, @y]
  end
end

case Pt.new(1, 2)
in [5, _] then p :five
in [1, y] then p y
end

# 入れ子の Hash のパターンの **rest が nil（一番外の Hash のパターンなら一致する）
case {user: {name: "ann", role: :admin, id: 7}}
in {user: {name:, **others}} then p [name, others]
end

# 1つのパターンの `|` の左右で deconstruct を呼び直す（CRuby は1回。2回目の値で右が合ってしまう）
class Cnt
  def initialize
    @n = 0
  end

  def deconstruct
    @n += 1
    puts "dc #{@n}"
    [@n]
  end
end
p((Cnt.new in [0] | [2]))
p((Cnt.new in ([0] | [2])))

# 名前のない `**` の Hash のパターンで deconstruct_keys にキーの配列でなく nil を渡す
class AnonKeys
  def deconstruct_keys(k)
    p k
    {a: 1, b: 2}
  end
end
p((AnonKeys.new in {a: 1, **}))

# `**rest` は、元の Hash の既定値を引きつぐ（Spinel は引きつがない）
with_default = Hash.new(5)
with_default[:k] = 1
case with_default
in {k: 1, **others} then p others, others[:none], with_default
end
