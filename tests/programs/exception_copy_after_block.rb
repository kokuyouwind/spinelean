# ブロックを渡して作る例外クラスの、写し（docs/decisions/2026-12-27-core-inheritance-review.md）
class Marked < StandardError
  def initialize(text = "none") = super(block_given? ? yield(text) : text)
  def loud = message.upcase
end

e = Marked.new("f") { |x| x + "!" }
p e.message, e.dup.message, e.loud
begin
  raise e, "again"
rescue Marked => x
  p x.message, x.loud
end
