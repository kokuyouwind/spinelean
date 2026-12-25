# `x.to_s` は、x が数なら新しい String、String なら x 自身を返す（docs/decisions/2026-12-25-string-receivers.md）。
# そのまま足すと、String を渡したときだけ、渡した String が変わる。
# 仕様の証明: lean/SpinelSem/Specs/WithUnit.lean
def with_unit(x)
  text = x.to_s
  text << "px"
  text
end

p with_unit(12)
p with_unit(-3)
s = "4#{5}"
p with_unit(s)
p s
p with_unit(s).equal?(s)
