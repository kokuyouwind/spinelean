# 段階40: 例外クラスを継承した自前の例外クラス（raise・rescue・is_a?）と、ヒープに置くクラスの継承。
class AppError < StandardError
end

class NotFound < AppError
end

class Counter
  attr_reader :count

  def initialize
    @count = 0
  end

  def add(n)
    @count = @count + n
    self
  end
end

class StepCounter < Counter
  def initialize(step)
    super()
    @step = step
  end

  def tick
    add(@step)
  end
end

def find(x)
  if x > 3
    raise NotFound, "not found: #{x}"
  end
  x * 2
end

begin
  puts find(1)
  puts find(5)
rescue AppError => e
  puts "app error: " + e.message
  puts e.is_a?(NotFound)
  puts e.is_a?(StandardError)
  puts e.is_a?(RuntimeError)
end

begin
  raise AppError
rescue NotFound
  puts "not reached"
rescue => e
  puts e.message
end

begin
  find(10)
rescue StandardError => e
  puts e.message
end

c = StepCounter.new(3)
c.tick
c.tick
puts c.count
puts c.is_a?(Counter)
d = Counter.new
d.add(2)
puts d.count
raise NotFound, "bye"
