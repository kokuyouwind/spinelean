# クラスの name と to_s は、毎回同じ凍結した String を返す。入れ子のクラスでも同じ（docs/decisions/2026-12-28-object-methods.md）
class Outer; end
class Outer::Inner; end

m = Outer::Inner
p m.name, m.name.equal?(Outer::Inner.name), m.name.frozen?
p m.to_s.equal?(m.to_s), m.to_s.frozen?
