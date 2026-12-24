# spinel-bug: reports/2026-12-24-default-proc-on-parameter.md
# 引数で受け取った Hash への `default_proc=`
def fill(h)
  h.default_proc = proc { |_, k| k.upcase }
  h
end
p fill({ "x" => "y" })["ab"]
