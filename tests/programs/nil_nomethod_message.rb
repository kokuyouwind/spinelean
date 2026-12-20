# nil・true・false の NoMethodError のメッセージと、nil のキーの KeyError（CRuby 4.0 の形。
# docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）
def try_add(x)
  x + 1
rescue NoMethodError => e
  e.message
end
p try_add(nil)
p try_add(true)
p try_add(false)
p try_add(:a)
h = { nil => 1, 2 => 3 }
p h.fetch(nil)
h.delete(nil)
begin
  h.fetch(nil)
rescue KeyError => e
  p e.message
end
a = [1, nil]
begin
  a[1] > 2
rescue NoMethodError => e
  p e.message
end
