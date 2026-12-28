# spinel-bug: reports/2026-12-28-missing-operators.md
# inject に渡した名前は、クラスの method_missing にも届く
class Trace
  def self.method_missing(name, *args) = [name, args]
end
p [Trace, 5].inject(:foo)
