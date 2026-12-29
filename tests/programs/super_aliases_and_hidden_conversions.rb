# super を使うメソッドの別名・見えない変換のメソッド・モジュールの private（docs/decisions/2026-12-29-definition-rest.md）
class Base
  def add(x) = "base #{x}"
  def push(x) = "base push #{x}"
end

class Child < Base
  def add(x) = "child #{super}"
  alias push add
  def add(x) = "new #{x}"
end
p Child.new.push(1), Child.new.add(2)

class Word
  private def to_str = "word"
  private def to_ary = [1, 2]
end
p "a " + Word.new, [0] + Word.new
a, b = Word.new
p a, b

module Table
  KEYS = [:a]
  def self.keys? = const_defined?(:KEYS)
  private

  def hidden = :hidden
end

class Page
  include Table
  def show = method(:line).call(hidden)
  def line(x) = [x, x]
end
p Table.keys?, Page.new.show
