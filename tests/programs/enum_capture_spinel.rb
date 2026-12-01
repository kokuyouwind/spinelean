# spinel-bug: reports/2026-12-01-select-reject-reread.md
# 段階18: 配列の reject はブロックに渡した値を残す（CRuby の ary_reject）。Hash の select・reject は Hash の写しを回すので、
# ブロックの中で元の Hash を書き換えても渡される組と結果は変わらない（rb_hash_select・rb_hash_reject）。
# Spinel はどちらもブロックの後の値を使う。CRuby と Lean の両モードは 1、4、2、2 を出す
ys = [1, 2, 3]
b = ys.reject { |x| ys[0] = 9 if x == 1; false }
puts b[0]
h = {1 => 2, 3 => 4}
s = h.select { |k, v| h[3] = 99 if k == 1; true }
puts s[3]
r = h.reject { |k, v| h[1] = 7; false }
puts r[1]
t = h.select { |k, v| h[5] = 1; true }
puts t.size
