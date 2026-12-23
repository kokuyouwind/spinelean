# メソッドのキーワード引数（docs/decisions/2026-12-23-source-rewrite.md）
def label(name, size: 1, color: "red", **rest)
  "#{name}/#{size}/#{color}/#{rest.size}"
end

def area(width:, height: width * 2)
  width * height
end

def tail(first, second = 2, *others, last: 9)
  [first, second, others, last]
end

def plain(x, opts = {})
  [x, opts]
end

class Shape
  attr_reader :sides, :name

  def initialize(sides, name: "none")
    @sides = sides
    @name = name
  end

  def scale(by:, plus: 0) = @sides * by + plus
end

class Square < Shape
  def initialize(name: "square") = super(4, name: name)
end

puts label("a")
puts label("b", color: "blue", size: 3)
puts label("c", weight: 1, size: 2, depth: 5)
puts area(width: 3)
puts area(height: 4, width: 3)
p tail(1), tail(1, 5, last: 0), tail(1, 5, 6, 7)
p plain(1, a: 2), plain(1)
s = Square.new
puts s.name, s.sides, s.scale(by: 2), s.scale(plus: 1, by: 3)
puts Square.new(name: "tile").name

# 引数は書いた順に評価する
def show(x)
  puts x
  x
end
puts area(height: show(4), width: show(5))

begin
  area(height: 1)
rescue ArgumentError => e
  puts e.message
end
begin
  area(width: 1, depth: 2)
rescue ArgumentError => e
  puts e.message
end

opts = { width: 2, height: 5 }
puts area(**opts)
puts label("d", **{ size: 7 })
begin
  area(**{ height: 5 })
rescue ArgumentError => e
  puts e.message
end
