# 例外の new に渡した name・args・receiver・key（docs/decisions/2027-01-01-argument-rest-stops.md）
class Foo
  attr_reader :key
  def initialize = @key = 1
  def name = "foo"
end
def t
  p yield
rescue ArgumentError, NoMethodError, NameError => e
  p e.class
  p e.message[0, 60]
end
e = KeyError.new("k", receiver: { a: 1 }, key: nil)
t { e.key }
t { e.receiver }
e = KeyError.new("k", receiver: nil)
t { e.key }
t { e.receiver }
t { e.name }
n = NameError.new("x")
t { n.name }
t { n.receiver }
t { n.args }
t { NoMethodError.new.args }
t { NoMethodError.new.message }
t { NoMethodError.new(nil, "str", nil, nil).private_call? }
t { NoMethodError.new(nil, "str", nil, 3).name }
t { FrozenError.new("x", receiver: 4).receiver }
t { FrozenError.new("x").receiver }
t { Foo.new.name }
t { Foo.new.key }
t { nil.name }
begin
  5.foo(1)
rescue => e
  t { e.name }
  t { e.args }
  t { e.receiver }
end
begin
  begin
    raise KeyError.new("m", key: 3)
  rescue KeyError => e
    p e.key
    raise
  end
rescue => f
  p f.key, f.message
end
begin
  raise NoMethodError, "zz"
rescue => e
  p e.message
end
o = [1]
t { NoMethodError.new("m", :go, [1, 2], true, receiver: o).receiver.equal?(o) }
t { NoMethodError.new("m", :go, [1, 2], true).args }
t { NoMethodError.new("m", :go, [], true).private_call? }
begin
  raise KeyError.new("m", key: 3), "over"
rescue KeyError => e
  t { e.message }
  t { e.key }
end
