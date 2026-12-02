# 段階40: 継承（class C < P）・super・is_a? の目標プログラム。
class Animal
  attr_reader :name

  def initialize(name)
    @name = name
  end

  def speak
    "..."
  end

  def intro
    name + " says " + speak
  end
end

class Dog < Animal
  def speak
    "Woof"
  end
end

class Puppy < Dog
  def initialize(name, age)
    super(name)
    @age = age
  end

  def speak
    super + "!"
  end

  def age
    @age
  end
end

class Cat < Animal
  def intro
    super + " (purr)"
  end
end

puts Animal.new("a").intro
puts Dog.new("d").intro
p = Puppy.new("p", 1)
puts p.intro
puts p.age
puts Cat.new("c").intro
puts p.is_a?(Dog)
puts p.is_a?(Animal)
puts Dog.new("x").is_a?(Puppy)
puts Cat.new("y").is_a?(Dog)
puts p.is_a?(Object)
puts p.is_a?(Comparable)
