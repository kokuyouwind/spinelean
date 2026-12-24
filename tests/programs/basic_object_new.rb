# BasicObject.new の値と、例外の name（docs/decisions/2026-12-25-basic-object-new.md）
class Tag
  attr_reader :name

  def initialize(name)
    @name = name
  end
end

def report
  yield
  puts "ok"
rescue NoMethodError => e
  puts "#{e.name.inspect} #{e.args.inspect}: #{e.message}"
rescue NameError => e
  puts "#{e.name.inspect}: #{e.message}"
end

blank = BasicObject.new
tag = Tag.new("red")

# Object のメソッドも持たない
[tag, blank].each do |x|
  report { x.name }
  report { x.nil? }
  report { x.dig(9) }
  report { x.zork(1, 2) }
end

# BasicObject のメソッドは持つ
p blank == blank, blank.equal?(tag), !blank, blank != tag

begin
  blank.fetch(:a)
rescue NoMethodError => e
  p e.receiver.equal?(blank), e.name
end

begin
  tag.missing_part
rescue NoMethodError => e
  p e.name
end

begin
  Later
rescue NameError => e
  p e.name
end

class Later
end
