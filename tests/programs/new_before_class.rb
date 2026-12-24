# 定義していないクラスの new は、引数を評価する前に NameError になる。文に出る名前には、クラスやモジュールの中なら外側の名前がつく
def note(x)
  puts "arg #{x}"
  x
end

class Maker
  def make(x)
    Later.new(note(x))
  end
end

module Shop
  def self.make
    Later.new(note(1))
  end
end

def message
  yield
rescue NameError => e
  "#{e.class}: #{e.message}"
end

puts message { Later.new(note(1)) }
puts message { Gone.new }
puts message { Maker.new.make(2) }
puts message { Shop.make }

class Later
  def initialize(x)
    @x = x
  end

  def x
    @x
  end
end

puts Later.new(note(3)).x
puts Maker.new.make(4).x
puts Shop.make.x
puts message { Gone.new }
