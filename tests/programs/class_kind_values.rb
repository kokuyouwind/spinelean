# クラスを変数で渡す `x.is_a?(k)`・`x.instance_of?(k)`（docs/decisions/2026-12-27-reflection-calls.md）
module Walks; end

class Animal; end

class Dog < Animal
  include Walks

  def same_kind?(k) = is_a?(k)
end

def kind_names(x, kinds) = kinds.select { |k| x.is_a?(k) }.map(&:to_s)

kinds = [Animal, Dog, Integer, String]
[Dog.new, Animal.new, 3, "s", nil].each { |x| puts kind_names(x, kinds).join(",") }

def exact?(x, k) = x.instance_of?(k)
p exact?(Dog.new, Animal), exact?(Dog.new, Dog), exact?(3, Integer)
p Dog.new.same_kind?(Animal), Dog.new.is_a?(Walks), Dog.is_a?(Class), 3.is_a?(Class)
