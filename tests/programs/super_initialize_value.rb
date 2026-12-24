# 値を使う initialize の super、引数を渡しすぎる super（docs/decisions/2026-12-24-respond-to.md）
class Base
  attr_reader :log

  def initialize(x)
    raise ArgumentError, "negative" if x < 0

    @log = ["base #{x}"]
  end
end

class Quiet < Base
  def initialize(x)
    super rescue @log = [$!.message]
  end
end

class Maybe < Base
  def initialize(x) = (x > 5 ? super : @log = [:small])
end

class Root
  attr_reader :error

  def initialize(*rest)
    super
  rescue ArgumentError => e
    @error = e.message
  end
end

p Quiet.new(2).log, Quiet.new(-1).log, Maybe.new(9).log, Maybe.new(1).log
p Root.new.error, Root.new(1, 2).error
