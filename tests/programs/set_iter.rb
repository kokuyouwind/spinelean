# spinel-bug: reports/2026-12-14-set-add-during-each.md
# each の途中で Set を書き換える形（CRuby 4.0.4。docs/decisions/2026-12-14-set-rest.md）
def run(name)
  s = Set[1, 2, 3]
  r = []
  begin
    s.each { |x| r << x; yield s, x }
    p [name, :ok, r, s]
  rescue => e
    p [name, e.message, r, s]
  end
end
run(:add_existing) { |s, x| s << 2 }
run(:add_new) { |s, x| s << 9 if x == 2 }
run(:delete_later) { |s, x| s.delete(3) if x == 1 }
run(:delete_current) { |s, x| s.delete(x) }
run(:clear) { |s, x| s.clear if x == 1 }
run(:merge) { |s, x| s.merge([1]) }
run(:replace) { |s, x| s.replace([1, 2, 3]) if x == 1 }
run(:map) { |s, x| s.map! { |v| v } if x == 1 }
run(:select) { |s, x| s.select! { |v| v != 3 } if x == 1 }
run(:subtract) { |s, x| s.subtract([3]) if x == 1 }
run(:reset) { |s, x| s.reset if x == 1 }
s = Set[1, 2]
p s.find { |v| v == 1 }
s << 3
p s
begin
  s.min { |a, b| s << 7; a <=> b }
rescue => e
  p e.message
end
begin
  Set[1, 2].min { |a, b| nil }
rescue => e
  p e.message
end
