# 継承したクラスを自動で登録するフックと、自分と同じクラスのオブジェクトを作るメソッドの仕様
# （docs/decisions/2026-12-23-class-hooks.md）
# 仕様は lean/SpinelSem/Specs/ShapeRegistry.lean

class Shape
  KINDS = []

  # 下のクラスができるたびに Ruby が呼ぶ
  def self.inherited(k)
    KINDS << k
  end

  # 登録した i 番目のクラスのオブジェクト
  def self.build(i, n)
    KINDS[i].new(n)
  end

  attr_reader :size

  def initialize(n)
    @size = n
  end

  # 大きさを k 倍にした、自分と同じクラスのオブジェクト
  def scale(k)
    self.class.new(@size * k)
  end

  def area = 0
end

class Square < Shape
  def area = size * size
end

class Bar < Shape
  def area = size * 2
end

p Shape::KINDS
puts Shape.build(0, 3).scale(2).area
puts Shape.build(1, 3).scale(2).area
p Shape.build(1, 3).scale(2).class
