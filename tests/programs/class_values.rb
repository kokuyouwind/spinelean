# x.class と、値として書いたクラスの定数（docs/decisions/2026-12-22-class-values.md）
class Animal
  def kind
    self.class
  end

  def label
    "<#{self.class.name}>"
  end

  def same_kind?(o)
    o.class == self.class
  end
end

class Dog < Animal
end

class BadInput < StandardError
end

Pair = Struct.new(:a, :b)
Point = Data.define(:x)

p 1.class, 1.5.class, "a".class, :a.class, nil.class, true.class, false.class
p [].class, {}.class, (1..2).class, (1.0..2.0).class, proc { 1 }.class, Set[1].class
p Rational(1, 3).class, Complex(1, 2).class, /a/.class, "ab".match(/a/).class
p [1].each.class, 1.step(10, 3).class, Mutex.new.class, Queue.new.class, Time.at(0).class
p 1.class.class, Integer.class
p Animal.new.kind, Dog.new.kind, Pair.new(1, 2).class, Point.new(x: 1).class

puts Dog.new.label, Animal.new.label
puts Dog.new.class
print 1.class, " ", Dog.new.class, "\n"
puts "#{1.class}/#{Dog.new.class}"
puts [1.class, ["a".class]]
p [Integer, 1, { a: String }], Integer.name, Dog.to_s, 2.5.class.inspect, Dog.new.class.name.size

p Dog.new.same_kind?(Dog.new), Dog.new.same_kind?(Animal.new)
p 1.class == Integer, 1.class != Integer, 1.class == String, Dog.new.class == Animal
p Dog.new.instance_of?(Dog), Dog.new.instance_of?(Animal), 3.instance_of?(Integer), 3.instance_of?(Numeric)

p Integer === 1, Integer === 1.5, Numeric === 1.5, Object === nil, Class === Integer, Class === 1
p Animal === Dog.new, Dog === Animal.new, Pair === Pair.new(1, 2), Dog === nil
p [1, "a", :b, 2.0, 3].grep(Integer), [1, 2].all?(Integer), [1, "a"].any?(String), [1, "a"].none?(Symbol)
p [1, "a", 2.0].map(&:class), [1, "a", nil].map { |v| v.class.name }
p [Integer, String].include?(String), [Integer, String].index(String), [Integer, String].include?(Float)

k = Integer
p k, k === 3, k == Integer, k.name

begin
  raise BadInput, "no"
rescue StandardError => e
  p e.class, e.class == BadInput, e.class == StandardError
  puts "#{e.class}: #{e.message}"
end

begin
  Integer("zz")
rescue ArgumentError => e
  p e.class, e.class.to_s
end
