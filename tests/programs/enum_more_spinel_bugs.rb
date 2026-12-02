# 段階45: 残りの Enumerable で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enum-to-h-message.md
# Spinel は Enumerable#to_h の要素の誤りのメッセージが CRuby と違う（Array#to_h の古い書き方に「at 0」がつき、nil を NilClass と書く）。
# また段階44 の reports/2026-12-02-enumerable-each-not-stopped.md と同じく、sort_by・group_by・each_slice のブロックの break で
# each を最後まで回してしまう
class Countdown
  include Enumerable

  def initialize(n)
    @n = n
  end

  def each
    i = @n
    while i > 0
      yield i
      i -= 1
    end
    self
  end
end

class Loud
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

begin
  Countdown.new(2).to_h { |i| i }
rescue TypeError => e
  puts "TypeError: #{e.message}"
end
begin
  Countdown.new(2).to_h { |i| [i] }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  Countdown.new(2).to_h { |i| nil }
rescue TypeError => e
  puts "TypeError: #{e.message}"
end

# break で途中で止める（CRuby は each も止まる）
p Loud.new([1, 2, 3]).sort_by { |x| break x * 100 if x == 2; x }
p Loud.new([1, 2, 3]).group_by { |x| break :stop if x == 2; x }
p Loud.new([1, 2, 3]).each_slice(2) { |s| break s }
p Loud.new([1, 2, 3]).each_cons(2) { |s| break s }

