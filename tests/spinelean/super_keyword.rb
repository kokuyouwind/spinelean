# super にキーワード引数を渡す形は読めない。check が落ちずに行番号つきで知らせることの確認
class Base
  def initialize(k)
    @k = k
  end
end

class Child < Base
  def initialize
    super(k: 2)
  end
end

p Child.new
