# 上のクラスがもう include しているモジュールを、もう一度 include しても、メソッドを探す順は変わらない（docs/decisions/2026-12-24-method-table.md）

module Tag
  def tag = "module"
end

class Base
  include Tag
  def tag = "base"
end

class Derived < Base
  include Tag
end

class Other
  include Tag
end

puts Base.new.tag, Derived.new.tag, Other.new.tag
p Derived.new.is_a?(Tag)
