# 文字列リテラルは、CRuby では書き換えできて、Spinel では凍結している（docs/decisions/2026-12-25-string-literals.md）。
# 凍結していたら複製してから足すと、どちらでも同じ結果になる。
# 仕様の証明: lean/SpinelSem/Specs/TaggedName.lean
def tagged(name)
  out = name || "guest"
  out = String.new(out) if out.frozen?
  out << "!"
  out
end

p tagged(nil)
p tagged(nil)
s = "user #{1}"
p tagged(s).equal?(s)
p s
