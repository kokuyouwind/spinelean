# spinel-refuses: 固定した版の Spinel は、受け手の決まらない instance_exec に渡すブロックの行き先を追えず、NotImplementedError にする
# 自作の instance_exec と、その super（docs/decisions/2026-12-27-runtime-calls.md）。
class Host
  def initialize = @v = 3
  def instance_exec(*a, &b) = [:own, a.size, super]
end

class Other
  def initialize = @v = 4
end

def run(o, *a, &b) = o.instance_exec(*a, &b)

p run(Host.new, 1, 2) { |x, y| x + y + @v }
p run(Other.new, 1) { |x| x + @v }
