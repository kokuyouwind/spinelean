# freeze に引数がある・凍結しない・クラスの値の freeze（docs/decisions/2027-01-01-argument-rest-stops.md）
class Q; def freeze = 1; def frozen? = 2; end
p Q.new.freeze, Q.new.frozen?, nil.frozen?, 1.freeze, (1..2).freeze, :a.frozen?
p [Q.new].map(&:freeze)
class V; def freeze = 5; end
p V.new.freeze
def m(x) = x.freeze
p m(V.new), m("s"), m(nil)
class Y; def freeze = 5; end
p({a: Y.new}.each_value(&:freeze).size, {a: 1}.map(&:frozen?), [Y.new, 1].map(&:freeze))
p({a: 1}.each(&:freeze))
