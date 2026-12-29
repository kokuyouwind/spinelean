# spinel-refuses: 式の中の、モジュールの `[]` への `||=` を Spinel が断る
# クラスとモジュールの関数の `[]`・`[]=` への `||=`・`&&=`・`+=`。添字は1度だけ求め、値は `[]=` の答えでなく右辺
module State
  class << self
    def [](k) = (puts "get"; store[k])
    def []=(k, v)
      puts "set"
      store[k] = v
      :ignored
    end
    def store = (@store ||= {})
  end
end

class Count
  def self.[](k) = (@c ||= Hash.new(0))[k]
  def self.[]=(k, v)
    (@c ||= Hash.new(0))[k] = v
  end
end

def key = (puts "key"; :a)

p(State[key] ||= 3)
p(State[key] ||= 4)
p(State[key] += 5)
p(State[key] &&= nil)
p(State[key] &&= 1)
Count[:x] += 2
Count[:x] += 3
p Count[:x]
