# 本体のある例外クラスの、`class << self`・改行のある文面・凍結した例外・値にしたクラス（docs/decisions/2026-12-27-core-inheritance-review.md）
class Refused < StandardError
  class << self
    def of(reason) = new(reason)
  end

  def initialize(reason = "none") = super("<#{reason}>")
  def fatal? = true
end

begin
  raise Refused.of("a")
rescue Refused => e
  p e, e.fatal?
end

p Refused.new("two\nlines")

kept = Refused.new("kept").freeze
begin
  begin
    raise "first"
  rescue
    raise kept
  end
rescue Refused => e
  p e.message, e.cause
end

# 自分の fail は、例外を起こさない
class Kept < StandardError
  def self.fail(x) = x
  def self.made = fail(new("kept"))
  def code = 1
end
begin
  raise "first"
rescue
  p Kept.made.cause, Kept.made.code
end
