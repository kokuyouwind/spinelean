# 呼び先が文面から決まらないキーワード引数（docs/decisions/2026-12-24-keyword-box.md）
def note(x)
  puts "arg #{x}"
  x
end

class Shape
  def draw(x, y = note(5), *rest, color: note(:red), **opts, &b) = [x, y, rest, color, opts, b ? b.call(x) : nil]
  alias paint draw
end

class Dot < Shape
  def draw(x, size: 1, color: :blue) = [:dot, size, super(x, color: color)]
end

class Text
  def draw(*words) = words
  def paint(...) = draw(...)
end

def try
  p yield
rescue ArgumentError => e
  puts e.message
end

SHAPES = [Shape.new, Dot.new, Text.new]
SHAPES.each { |s| try { s.draw(1) } }
SHAPES.each { |s| try { s.draw(note(1), color: note(:green)) } }
SHAPES.each { |s| try { s.draw(1, 2, 3, size: 4) { |v| v * 10 } } }
SHAPES.each { |s| try { s.paint(7, **{ size: 2 }) } }
SHAPES.each { |s| try { s.draw(*[8], **{}) } }
SHAPES.each { |s| try { s.draw } }

class Strict
  def draw(x, size:, color:) = [x, size, color]
end

[Strict.new, Dot.new].each do |s|
  try { s.draw(1, size: 2, color: 3) }
  try { s.draw(1, size: 2) }
  try { s.draw(1) }
  try { s.draw(1, size: 2, color: 3, z: 4, w: 5) }
end
