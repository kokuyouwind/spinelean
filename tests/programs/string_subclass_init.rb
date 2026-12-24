# String を継承するクラスの initialize・インスタンス変数・クラスの関数・super。
# 読む前に、受け手を引数にとる関数に書き換える（harness/source_rewrite_core_subclass.rb）。
class Title < String
  attr_reader :level

  def initialize(text, level = 1)
    super(text)
    @level = level
  end

  def self.section(text)
    new(text, 2)
  end

  def upcase
    super + "!"
  end

  def line
    "#" * @level + " " + self
  end
end

a = Title.new("abc")
b = Title.section("def")
puts a.level
puts b.level
puts a.upcase
puts b.line
puts a.length
puts a == "abc"
puts b.is_a?(String)
