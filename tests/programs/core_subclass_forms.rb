# Array・Hash・String を継承したクラスの super・send・instance_eval（docs/decisions/2026-12-27-core-inheritance.md）
class Pile < Array
  def push(*xs, last) = super(*xs, last * 10)
  def [](*at) = super(*at)
  def second = self[1]
end

class Defaults < Hash
  def [](key) = super(key) || :none
  def to_hash = self
end

class Label < String
  def [](at) = "<#{super}>"
  def shout = upcase + "!"
end

pile = Pile.new([1, 2])
pile.push(3, 4)
p pile, pile[0], pile[1, 2], pile.second
p pile.send(:second), pile.public_send(:size), pile.send("first", 2)
p pile.instance_eval { size + second() }, pile.instance_exec(5) { |n| first() + n }

table = Defaults.new
table[:a] = 1
p table[:a], table[:b], table.send(:length), table.instance_eval { keys() }

label = Label.new("abc")
p label[0], label[0..1], label.shout, label.send(:shout), label.instance_eval { shout() + self }
