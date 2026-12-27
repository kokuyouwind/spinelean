# 組み込みのメソッドが返す String が、同じオブジェクトか、凍結しているか（docs/decisions/2026-12-27-object-identity.md）
class Foo; end

def same?(a, b) = a.equal?(b)

p same?(:ab.name, :ab.name), :ab.name.frozen?
p same?(Foo.name, Foo.name), Foo.name.frozen?
p same?(true.to_s, true.to_s), true.to_s.frozen?
p same?(nil.inspect, nil.inspect), same?(12.to_s, 12.to_s)
h = { "key" => 1 }
k = h.keys[0]
p k.frozen?, same?(k, k)
m = "abc".match(/b/)
p same?(m[0], m[0]), m.pre_match.frozen?
a = -"lit"
p same?(a, -"lit"), a.frozen?
b = "one" + "two"
p b.frozen?, same?(b, "onetwo")
b << "!"
p b

begin
  raise ArgumentError, "bad"
rescue ArgumentError => e
  p same?(e, $!), same?(e, e.exception), same?(e, e.exception("other"))
  begin
    raise TypeError, "worse"
  rescue TypeError => f
    p same?(f.cause, e), same?(f, e)
  end
end
