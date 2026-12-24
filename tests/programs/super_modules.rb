# `super`: モジュール・クラスの関数・ブロック・ダイヤモンドの include と、次のメソッドがないとき。
# 読む前に、次のメソッドの直接の呼び出しに書き換える（harness/source_rewrite_super.rb）。
module Loud
  def say(word)
    super(word + "!")
  end
end

module Twice
  def say(word)
    super + super
  end
end

class Speaker
  def say(word)
    "[" + word + "]"
  end

  def each_word(count)
    i = 0
    while i < count
      yield "w" + i.to_s
      i += 1
    end
    count
  end

  def self.make(size)
    "Speaker" + size.to_s
  end
end

class LoudSpeaker < Speaker
  include Loud
  include Twice

  def say(word)
    "<" + super + ">"
  end

  # 引数もブロックも書かない super は、今の引数の値と、受け取ったブロックを渡す
  def each_word(count)
    count += 1
    super
  end

  def self.make(size)
    "Loud" + super(size * 2)
  end
end

class QuietSpeaker < Speaker
  include Twice

  def each_word(count)
    super(count) { |w| yield w + "." }
  end
end

# 次のメソッドがない super は、呼んだときに NoMethodError になる
module Lonely
  def alone(n)
    return n if n < 1
    super
  end
end

class Hermit
  include Lonely
end

puts LoudSpeaker.new.say("hi")
puts QuietSpeaker.new.say("hi")
puts LoudSpeaker.make(3)
puts QuietSpeaker.make(3)
puts LoudSpeaker.new.each_word(1) { |w| puts w }
puts QuietSpeaker.new.each_word(2) { |w| puts w }
puts Hermit.new.alone(0)
begin
  Hermit.new.alone(1)
rescue NoMethodError
  puts "no method"
end
