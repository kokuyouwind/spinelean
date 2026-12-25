# `prepend` した initialize が Array.new の既定値を変える形
# （harness/source_rewrite_core_init.rb。docs/decisions/2026-12-25-core-initialize.md）。
# 証明の対象は blank_row。prepend した後は、幅だけを渡しても 0 が並ぶ。

def blank_row(width) = Array.new(width)

module ZeroFilled
  def initialize(size = 0, value = 0)
    super
  end
end
class Array
  prepend ZeroFilled
end

p blank_row(3)
p blank_row(0)
p Array.new, Array.new(2, 7)
p blank_row(4).sum
