# spinel-bug: reports/2026-12-23-class-function-super-self.md
# クラスの関数の super で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# CRuby では、super で呼んだ上のクラスの関数の中の self は下のクラスのままで、レシーバなしの呼び出しは下のクラスの関数を先に探す。
# Spinel は、上のクラスの関数の中のレシーバなしの呼び出しを、上のクラスの関数に決めてしまう
class A
  def self.f(n) = "A#{n}" + g
  def self.g = "ag"
end

class B < A
  def self.f(n) = "B" + super(n)
  def self.g = "bg"
end

p B.f(2)
