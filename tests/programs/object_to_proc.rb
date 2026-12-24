# `&x` が x の to_proc を呼ぶ形（docs/decisions/2026-12-24-implicit-conversions-2.md）
class Scale
  def initialize(by) = @by = by

  def to_proc
    by = @by
    proc { |x| x * by }
  end
end

def give(&block) = block.nil? ? :none : block.call(5)
def once = block_given? ? yield(6) : :none
def pass(value) = give(&value)

p give(&Scale.new(2)), once(&Scale.new(3)), pass(Scale.new(4)), pass(nil)
p [1, 2].map(&Scale.new(10))
p Scale.new(7).to_proc.call(1), pass(proc { |x| -x })

begin
  once(&Object.new)
rescue TypeError => e
  puts e.message
end
