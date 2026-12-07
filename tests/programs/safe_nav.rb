# 安全参照 `&.`（docs/decisions/2026-12-07-safe-nav-for.md）: レシーバが nil なら呼ばずに nil、そうでなければ呼ぶ。
# 引数はレシーバが nil でないときだけ評価する。false は nil ではないので呼ぶ。仕様の証明は lean/SpinelSem/Specs/SafeNav.lean
class Node
  attr_reader :val, :nxt

  def initialize(val, nxt)
    @val = val
    @nxt = nxt
  end
end

def len_or_nil(s)
  s&.length
end

def second_val(n)
  n&.nxt&.val
end

def count_calls(x)
  c = 0
  r = x&.push(c += 1)
  [r, c]
end

list = Node.new(1, Node.new(2, nil))
p second_val(list)
p second_val(Node.new(3, nil))
p second_val(nil)
p len_or_nil("abc")
p len_or_nil(nil)
p count_calls(nil)
p count_calls([0])
p false&.to_s
p nil&.length
a = [3, 1, 2]
p a&.map { |x| x * 2 }
b = nil
p b&.map { |x| x * 2 }
p b&.push(puts("not evaluated"))
p a&.push(puts("evaluated"))
