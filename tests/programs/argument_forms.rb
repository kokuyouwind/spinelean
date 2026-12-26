# 引数の形の残り（docs/decisions/2026-12-27-argument-forms.md）

# キーワードを取らないメソッドを `**h` で呼ぶと、空なら何も渡らず、空でなければ Hash が最後の引数になる
class Label
  attr_reader :text

  def initialize(text, options = nil)
    @text = "#{text}#{options.inspect}"
  end

  def self.build(text, **options) = new(text, **options)
end

puts Label.build("a").text
puts Label.build("b", size: 2).text

# 既定値の途中で例外を受け取る・例外を出す
def width(text, columns = (Integer(text) rescue 80), half = (columns.zero? ? raise(ArgumentError, "zero") : columns / 2))
  [columns, half]
end

p width("40")
p width("wide")
p width("wide", 10)
begin
  width("0")
rescue ArgumentError => e
  puts e.message
end

# 受け手が配列か Hash かわからない `*r`
def rows(table) = table.map { |*r| r }

p rows([1, [2, 3]])
p rows({ a: 1 })

# メンバーの順でない Data
Size = Data.define(:w, :h)
p Size.new(h: 2, w: 1)

# `*x` と混ぜて呼ぶ lambda
add = lambda { |a, b = 10| a + b }
xs = [1, 2]
p add.call(*xs)
p add.call(*[5])
