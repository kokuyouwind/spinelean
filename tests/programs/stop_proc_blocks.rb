# ブロックを受け取る Proc に &:sym を渡す形、同じ名前の引数、Method の値と省ける引数のブロック（docs/decisions/2026-12-30-block-and-file-stops.md）

pick = ->(&b) { (1..3).select(&b) }
p pick.call(&:odd?), pick.call { |x| x > 1 }
sizes = proc { |&b| b ? { a: 1 }.map(&b) : nil }
p sizes.call(&:size), sizes.call

l = ->(_, _, _ = 1, *_, _:, _: 2, **_, &_) { 0 }
p l.parameters, l.arity

def run(a) = [yield(a), yield]
def other(x = 1) = [x]
p run(3) { |t = 4| t }
p method(:other).call
