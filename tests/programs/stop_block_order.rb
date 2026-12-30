# キーワードの値を読んだ後に計算するブロック（docs/decisions/2026-12-30-block-and-file-stops.md）

class Say
  def to_proc = (puts "to_proc"; proc { |x| x })
end
class Holder
  attr_reader :v
  def initialize(a, k: 0, **r, &b) = (@v = [a, k, r, b && b.call(9)])
end

def say(x) = (puts x; x)
x = 1
[Holder].each do |c|
  p c.new(say(1), k: say(2), &Say.new).v
  p c.new(x, k: x, &(x += 1; Say.new)).v
  p c.new(x, k: say(x), z: x, &(x += 1; proc { |q| q + 1 })).v
end
