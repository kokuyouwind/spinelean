# x.class の値と、そのメソッド（docs/decisions/2026-12-22-exception-cause.md）
class Point
  def initialize(x)
    @x = x
  end
end
class AppError < StandardError; end

[1, 2.5, "s", :a, nil, true, false, [1], { a: 1 }, 1..2, Point.new(1)].each do |v|
  p v.class
end
puts 1.class, "#{"s".class}"
p 1.class == 2.class, 1.class == 1.0.class, 1.class != nil.class
p 1.class.name, Point.new(1).class.to_s, :a.class.inspect
begin
  raise AppError, "boom"
rescue => e
  puts "#{e.class}: #{e.message}"
  p e.class.name
end
p [1, "a", :b, 2].group_by { |v| v.class.name }
p [1, nil, "a"].map(&:class)

# 二項演算の TypeError・ArgumentError のメッセージは、nil・true・false だけ値で書く
[nil, true, "x", :s, [1]].each do |v|
  begin
    1 + v
  rescue TypeError => e
    puts e.message
  end
  begin
    2.5 * v
  rescue TypeError => e
    puts e.message
  end
  begin
    1 < v
  rescue ArgumentError => e
    puts e.message
  end
end
