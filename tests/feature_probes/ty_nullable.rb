class Node
  attr_accessor :nxt
  def initialize; @nxt = nil; end
end
n = Node.new
n.nxt = Node.new
p n.nxt.nxt == nil
