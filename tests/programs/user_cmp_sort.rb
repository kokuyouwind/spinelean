# ユーザーのクラスの <=> を使う Array の sort・min・max（docs/decisions/2026-12-08-user-cmp-sort.md）

class Money
  include Comparable
  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    cents <=> other.cents
  end
end

# Comparable を include しないクラスでも <=> があれば並べられる
class Version
  attr_reader :major, :minor

  def initialize(major, minor)
    @major = major
    @minor = minor
  end

  def <=>(other)
    c = major <=> other.major
    if c == 0
      minor <=> other.minor
    else
      c
    end
  end

  def label
    "#{major}.#{minor}"
  end
end

def cents_of(ms)
  ms.map { |m| m.cents }
end

def cheapest(ms)
  ms.min
end

wallet = [Money.new(300), Money.new(150), Money.new(299), Money.new(5)]
p cents_of(wallet.sort)
p cheapest(wallet).cents
p wallet.max.cents
p cents_of(wallet)
p Money.new(150) < Money.new(299)
p Money.new(5).between?(Money.new(1), Money.new(9))

vs = [Version.new(1, 10), Version.new(0, 9), Version.new(1, 2)]
puts vs.sort.map { |v| v.label }.join(" ")
puts vs.min.label
puts vs.max.label
p [Money.new(7)].sort.size
p [Money.new(7)].min.cents

# 直接書いた配列の min・max は先頭から順に x <=> いまの最小 を呼ぶ（呼ぶ順も CRuby と同じ）
class Loud
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def <=>(other)
    puts "#{n} <=> #{other.n}"
    n <=> other.n
  end
end

p [Loud.new(2), Loud.new(3), Loud.new(1)].min.n
p [Loud.new(2), Loud.new(3), Loud.new(1)].max.n
