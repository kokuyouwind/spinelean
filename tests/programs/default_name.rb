# frozen_string_literal: true

# 凍結した文字列リテラルと、計算した文字列の `frozen?`・`equal?`（docs/decisions/2026-12-25-string-identity.md）。
# 仕様の証明: lean/SpinelSem/Specs/DefaultName.lean
def guest_name?(name)
  shown = name || "guest"
  shown.frozen?
end

p guest_name?(nil)
p guest_name?("user #{1}")

def pick(flag, s) = flag ? s : "#{s}!"

s = "a#{2}"
p pick(true, s).equal?(s)
p pick(false, s).equal?(s)
t = pick(false, s)
t << "?"
p t, s
begin
  u = false || "lit"
  u << "x"
rescue FrozenError => e
  puts e.message
end
