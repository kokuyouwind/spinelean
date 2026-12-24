# merge のブロックと、値にしたクラスの `kind.new(…) { … }`（docs/decisions/2026-12-24-builtin-blocks.md）
class Tag
  attr_reader :text
  def initialize(price) = @text = yield(price)
end

class Blank
  attr_reader :text
  def initialize(price) = @text = [:blank]
end

# 両方の表にある品物は、ブロックが新しいほうの値段を選ぶ
def latest(old, new) = { tea: old }.merge({ tea: new }) { |_, before, after| after }[:tea]

# 新しい表にだけある品物では、ブロックは動かない
def untouched(old, new) = { tea: old }.merge({ milk: new }) { raise "not called" }[:tea]

# どちらのクラスの札を作るかは、動かすまで決まらない
def tagged(kind, price) = kind.new(price) { |x| [x, :yen] }.text

p latest(120, 150), untouched(120, 80)
[Tag, Blank].each { |kind| p tagged(kind, 200) }
