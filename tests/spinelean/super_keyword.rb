# super にキーワード引数を渡す形。親の initialize がキーワード引数を取らないので、Hash を渡す形に書き換えて読む（
# docs/decisions/2026-12-23-source-rewrite.md）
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
