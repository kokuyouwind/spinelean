# 書き換えの後も、式が CRuby と同じ順に動く（docs/decisions/2026-12-25-misfit-calls.md・2026-12-25-range-values-more.md）

# `&(式)` は、引数の数の例外より先に動く
def needs(a, k: 1) = [a, k]
xs = []
begin
  needs(*xs, &(puts("block"); nil))
rescue ArgumentError => e
  puts e.message
end

# nil になる端の式も動く
def lo
  puts "lo"
  nil
end
p "abc"[lo..]
p "abc"[lo..lo]
