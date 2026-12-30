# spinel-bug: reports/2026-12-30-removed-to-str.md
# 変換のメソッドを、使った後で消す（docs/decisions/2026-12-30-class-body-stops.md）

class Up
  def to_str = "up"
end

class Low < Up
  def to_str = "low"
end

x = Low.new
p "a" + x
class Low
  remove_method :to_str
end
p "a" + x
