# Struct の添字・each_pair・eql? と、Struct が include する Enumerable（docs/decisions/2026-12-13-struct-enumerable.md）
Point = Struct.new(:x, :y, :z) do
  def norm1
    self.sum { |v| v.abs }
  end
end

a = Point.new(3, -1, 2)
p a.size
p a.length
p a.values
p a.deconstruct
p a[0]
p a[-1]
p a[:y]
p a["z"]
a[1] = 7
p a
p(a[:x] = 4)
p(a["z"] = 5)
p a
[3, -4, :w, "w"].each do |k|
  begin
    p a[k]
  rescue IndexError => e
    puts "IndexError: #{e.message}"
  rescue NameError => e
    puts "NameError: #{e.message}"
  end
  begin
    a[k] = 0
  rescue IndexError => e
    puts "IndexError: #{e.message}"
  rescue NameError => e
    puts "NameError: #{e.message}"
  end
end
p(a.each_pair { |k, v| p [k, v] })
a.each_pair { |pair| p pair }
p a.eql?(Point.new(4, 7, 5))
p a == Point.new(4.0, 7, 5)
p a.eql?(5)

p a.map { |v| v * 2 }
p a.select(&:odd?)
p a.reject { |v| v > 4 }
p a.sort
p a.min
p a.max
p a.sum
p a.norm1
p a.include?(7)
p a.count(&:odd?)
p a.first
p a.first(2)
p(a.each_with_index { |v, i| p [v, i] })
p a.each_with_object([]) { |v, acc| acc << v + 1 }
p a.inject { |s, v| s * v }
p a.sort_by { |v| -v }
p a.find { |v| v > 4 }
p a.to_a.reverse
p a.zip([1, 2, 3])
p a.minmax
p a.tally
p a.group_by(&:odd?)
p a.partition { |v| v > 4 }
b = Point.new(1, nil, 1)
p b.uniq
p b.to_a.compact
p b.filter_map { |v| v && v + 1 }
p b.compact
p a.drop(1)
p a.drop(5)
begin
  a.drop(-1)
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
p(a.each_entry { |v| p v })
p a.one?
p b.one?
p a.one? { |v| v > 6 }
p a.one?(7)
