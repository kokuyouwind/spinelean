# 作った例外のクラスを定数に入れて raise する（docs/decisions/2026-12-27-core-inheritance-review.md）
class Wrapped < StandardError
  def initialize(m = "none") = super("<#{m}>")
end

KIND = Wrapped.new.class
begin
  raise KIND, "m"
rescue => e
  p e.class, e.message
end
