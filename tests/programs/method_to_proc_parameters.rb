# spinel-bug: reports/2026-12-28-method-proc-parameters.md
# 組み込みのメソッドから作った Proc の parameters は、Method の parameters と同じ
p 5.method(:+).to_proc.parameters
m = [1].method(:push)
p m.to_proc.parameters, m.to_proc.arity
