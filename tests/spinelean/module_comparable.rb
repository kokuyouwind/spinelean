# モジュールの関数・M::K・include Comparable のうち、spinelean の Ruby の外の形（bin/spinelean check の説明の確認）
module Shapes
  SIDES = 4
  def self.area(w)
    @scale * w
  end
  def self.new
    1
  end
end

class Plain
  include Comparable
  def size
    1
  end
end

class Base
  include Comparable
  attr_reader :n
  def initialize(n)
    @n = n
  end
  def <=>(other)
    @n <=> other.n
  end
end

class Child < Base
end

Pair = Struct.new(:a, :b) do
  include Comparable
end

def run
  Shapes::MISSING
end

# :new という名前の値があると、自作の new は書き換えない
CONSTRUCTOR = :new
