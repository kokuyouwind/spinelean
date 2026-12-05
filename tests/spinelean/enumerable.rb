# 段階44: include Enumerable のうち、spinelean の Ruby の外の形（bin/spinelean check の説明の確認）
class NoEach
  include Enumerable
  def size
    1
  end
end

class Pairs
  include Enumerable
  def each
    yield 1, 2
  end
end

class Paged
  include Enumerable
  def each(page)
    yield page
  end
end

class Base
  include Enumerable
  def each
    yield 1
  end
end

class Child < Base
end

Pair = Struct.new(:a, :b) do
  include Enumerable
end

class Other
  include Kernel
end
