# lean-out-of-model: cruby spinel
# `next` で止まった Fiber は、`ensure` へまだ進まない。初めから回し直す意味論は、そこに効果があれば対象外で止める
# （docs/decisions/2026-12-29-blockless-enumerable.md）
class Quiet
  def initialize = @open = false

  def each
    return to_enum(:each) unless block_given?

    begin
      yield 1
      yield 2
    ensure
      nil
    end
  end
end

class Loud < Quiet
  def each
    return to_enum(:each) unless block_given?

    begin
      yield 1
      yield 2
    ensure
      puts "close"
    end
  end
end

e = Quiet.new.each
p e.next, e.next
e = Loud.new.each
p e.next, e.next
