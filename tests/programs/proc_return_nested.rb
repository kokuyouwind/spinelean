# known-diff: spinel-nested-proc-return
# lean-out-of-model: spinel
# 段階16: proc や lambda の本体の中で作った proc の return。CRuby では外側のメソッド（lambda の中なら lambda）から戻るが、
# Spinel はその proc から戻るだけになる（reports/2026-12-01-nested-proc-return.md）。Lean の Spinel モードは対象外にする
def in_lambda
  l = lambda { pr = proc { return 1 }; pr.call; 2 }
  puts l.call
  3
end
puts in_lambda

def in_proc
  p = proc { q = proc { return 5 }; q.call; 6 }
  p.call
  9
end
puts in_proc
