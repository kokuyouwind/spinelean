# 読めない呼び出しがあっても、そこに来なければ最後まで動く。受け手が持たないメソッドなら NoMethodError になる
# （docs/decisions/2026-12-28-late-calls.md）
class Meter
  attr_reader :total

  def initialize = @total = 0

  def add(n)
    return system("beep") if n > 100
    @total += n
  end

  def dump = pp(self)
end

def shield
  yield
rescue NoMethodError, NameError => e
  puts "#{e.class}: #{e.message}"
end

m = Meter.new
[1, 2, 3].each { |n| m.add(n) }
puts m.total
trap("INT") { exit } if m.total > 100
caller(0).each { |x| p x } if m.total > 100
shield { 5.zork(1) }
shield { nil.blip }
shield { [m, 3][1].total_of { |x| x } }
shield { m.weigh }
puts "done"
