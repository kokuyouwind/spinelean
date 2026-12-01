# 段階3（値オブジェクト）の目標プログラム: 不変な連結リスト（空のリストは nil）。
# 定理は lean/SpinelSem/Specs/LinkedList.lean（長さ・連結・反転）。
class Node
  attr_reader :head, :tail

  def initialize(head, tail)
    @head = head
    @tail = tail
  end
end

def list_length(l)
  if l == nil
    0
  else
    1 + list_length(l.tail)
  end
end

def append(a, b)
  if a == nil
    b
  else
    Node.new(a.head, append(a.tail, b))
  end
end

def rev_onto(l, acc)
  if l == nil
    acc
  else
    rev_onto(l.tail, Node.new(l.head, acc))
  end
end

def reverse(l)
  rev_onto(l, nil)
end

def range_list(n)
  if n == 0
    nil
  else
    Node.new(n, range_list(n - 1))
  end
end

def show(l)
  if l == nil
    ""
  else
    "#{l.head} #{show(l.tail)}"
  end
end

a = range_list(3)
b = Node.new(10, Node.new(20, nil))
puts show(a)
puts show(append(a, b))
puts show(reverse(append(a, b)))
puts list_length(append(a, b))
puts list_length(nil)
