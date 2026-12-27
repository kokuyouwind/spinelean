# spinel-bug: reports/2026-12-28-send-initialize-with-subclass.md
# クラスの new を、allocate と initialize を呼ぶ関数の別名にする形の読み方（docs/decisions/2026-12-28-definition-names.md）
class Token
  attr_reader :text

  def initialize(text) = @text = text

  class << self
    def build(text = "?")
      token = allocate
      token.send(:initialize, text * 2)
      token
    end
    alias new build
  end
end

p Token.new("ab").text, Token.new.text, Token.build("c").text

class Loud < Token
  def initialize(text) = super(text + "!")
end

p Loud.new("x").text, Loud.build("y").class, [Token, Loud].map { |k| k.new("z").text }
