# クラスとモジュール自身のインスタンス変数を、名前で読み書きする（docs/decisions/2026-12-24-respond-to.md）
class Shelf
  @count = nil
  def self.count = instance_variable_get(:@count)
  def self.store(x) = instance_variable_set(:@label, x)
  def self.labelled? = instance_variable_defined?(:@label)
  def initialize = @count = :inside
end

class Small < Shelf; end

module Setting
  @level = 3
end

p Shelf.instance_variable_defined?(:@count), Shelf.count, Shelf.labelled?
Shelf.store("top")
p Shelf.labelled?, Small.labelled?, Shelf.instance_variable_get("@label"), Small.instance_variable_get(:@label)
Setting.instance_variable_set(:@level, 4)
p Setting.instance_variable_get(:@level)
[Shelf, Small, Shelf.new].each { |x| p x.instance_variable_defined?(:@count) }
