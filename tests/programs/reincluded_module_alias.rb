# 上のクラスがもう include したモジュールを、下のクラスでもう1度 include して別名を付ける（docs/decisions/2026-12-30-reincluded-modules.md）
module L
  def size = 3
end

module K
  include L
end

class P
  def size = 7
  include L
end

class N < P
  include L
  alias_method :old, :size
end

class R
  def size = 8
  include K
end

class S < R
  include L
  alias old size
end
p N.new.old, N.new.size, S.new.old, N.ancestors.first(3)
