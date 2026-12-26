# 既定値のブロックを持つ Hash を `&h` と to_proc で渡す形（parameters を聞くファイルは読まない。docs/decisions/2026-12-25-class-value-calls.md）
counts = Hash.new { |h, k| h[k] = k * 2 }
p [1, 2, 3].map(&counts), counts.size
double = counts.to_proc
p double.call(5), counts
