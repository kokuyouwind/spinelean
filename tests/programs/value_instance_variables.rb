# String・Array・Hash・Struct のインスタンス変数
Point = Struct.new(:x, :y)

class Label
  attr_accessor :note
end

def note(o) = o.instance_variable_get(:@note)

s = +"text"
a = [1, 2]
h = { k: 1 }
pt = Point.new(1, 2)
label = Label.new
[s, a, h, pt, label].each_with_index { |o, i| o.instance_variable_set(:@note, "n#{i}") }
p [s, a, h, pt, label].map { |o| note(o) }
p label.note, s, a, h, pt
p note("text"), [1, 2].instance_variable_defined?(:@note), a.instance_variable_defined?(:@note)

# 複製には写り、複製への代入は元に影響しない
t = s.dup
t.instance_variable_set(:@note, :changed)
p note(t), note(s), note(a.clone), note(h.merge({ z: 1 })), note(a.to_a), note(a + [])
s << "!"
p note(s), pt == Point.new(1, 2)

[["frozen"].freeze, :sym, 3, nil].each do |o|
  o.instance_variable_set(:@note, 1)
rescue FrozenError => e
  puts "#{e.class}: #{e.message}"
end
begin
  s.instance_variable_get("note")
rescue NameError => e
  puts e.message
end
