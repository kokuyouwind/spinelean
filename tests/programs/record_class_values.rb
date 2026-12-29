# クラスを値にして呼ぶ Struct と Data の new のキーワード
Pair = Struct.new(:a, :b)
Spot = Data.define(:a, :b)

class Plain
  attr_reader :a, :b

  def initialize(a: 0, b: 1)
    @a = a
    @b = b
  end
end

def make(k, **o)
  r = k.new(**o)
  puts "#{k}: #{r.a.inspect} #{r.b.inspect}"
rescue ArgumentError => e
  puts "#{k}: #{e.message}"
end

[Pair, Spot, Plain].each do |k|
  make(k, a: 1, b: 2)
  make(k, b: 2, a: 1)
  make(k, a: 1)
  make(k, a: 1, z: 2)
  make(k, a: 1, b: 2, y: 3, z: 4)
  make(k)
end
