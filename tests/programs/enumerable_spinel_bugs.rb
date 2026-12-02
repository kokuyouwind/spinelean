# 段階44: include Enumerable で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enumerable-each-not-stopped.md
# Spinel は、ブロックの break・any?/all? の打ち切り・min/sum の例外で each を止めず、最後まで回してしまう
class Three
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each do |x|
      puts "yield #{x}"
      yield x
    end
    puts "each done"
    self
  end
end

t = Three.new([1, 2, 3])
p t.map { |x| break 9 }
p t.select { |x| break 8 }
p t.inject { |s, x| break 6 if x == 2; s + x }
p t.any?
p t.all? { |x| x < 2 }
p t.none? { |x| x == 1 }
begin
  p Three.new([1, "a", 2]).min
rescue ArgumentError => e
  puts e.message
end
begin
  p Three.new(["a", 1, 2]).sum
rescue TypeError => e
  puts e.message
end
