# `==` を定義したクラスのオブジェクトを Float のパターンで調べる形で、CRuby と Spinel が違うもの（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-24-case-float-pattern-user-eq.md
# Spinel は、同じ `==` を Integer だけで呼んでいるプログラムでは、`when 2.0` で `==` を呼ばずに偽にする
class Level
  def initialize(n)
    @n = n
  end

  def ==(other)
    @n == other
  end
end

x = Level.new(2)
puts x == 9
puts(case x when 2.0 then "two" else "other" end)
