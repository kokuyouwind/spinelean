# spinel-refuses: recursive-method-with-block
# 段階5: 再帰するメソッドがブロックを受け渡す（each の中で、次のノードの each にブロックを渡して yield する）。
# CRuby では動くが、Spinel はブロックをインライン展開するので「ブロックを使い、自分を再帰で呼ぶメソッド」をコンパイルしない
# （2026-11-30 に確認）。spinelean の Ruby の外なので、CRuby と意味論の一致だけを確かめる
class Node
  attr_reader :val, :nxt

  def initialize(val, nxt)
    @val = val
    @nxt = nxt
  end

  def each
    yield @val
    if @nxt != nil
      @nxt.each { |x| yield x }
    end
    self
  end
end

l = Node.new(1, Node.new(2, Node.new(3, nil)))
acc = 0
l.each { |x| acc = acc * 10 + x }
puts acc
r = l.each { |x| puts x }
puts r.val
