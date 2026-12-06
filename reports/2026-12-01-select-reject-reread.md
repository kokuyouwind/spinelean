# 下書き: Array#reject と Hash#select・reject が、ブロックの後の値を使う

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階18（2026-12-01）で `select`・`reject` を意味論に入れるとき、CRuby の実装（`ary_reject`・
> `rb_hash_select`・`rb_hash_reject`）と Spinel を、ブロックの中で受け手を書き換えるプログラムで比べた。
> テスト: `tests/programs/enum_capture_spinel.rb`（`# spinel-bug:`）。ランダム差分テストはブロックの中で受け手を書き換えないので出ない。
> 束: T10・優先度: B

---

## `Array#reject`, `Hash#select` and `Hash#reject` read values after the block runs

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
ys = [1, 2, 3]
b = ys.reject { |x| ys[0] = 9 if x == 1; false }
puts b[0]          # CRuby: 1   Spinel: 9

h = {1 => 2, 3 => 4}
s = h.select { |k, v| h[3] = 99 if k == 1; true }
puts s[3]          # CRuby: 4   Spinel: 99

r = h.reject { |k, v| h[1] = 7; false }
puts r[1]          # CRuby: 2   Spinel: 7

t = h.select { |k, v| h[5] = 1; true }
puts t.size        # CRuby: 2   Spinel: 3
```

CRuby's `Array#reject` keeps the element it passed to the block (`ary_reject`), and `Hash#select` / `Hash#reject`
iterate over a copy of the hash (`rb_hash_select` / `rb_hash_reject` dup the hash and delete from the copy), so
changes made by the block to the receiver do not affect the result. Spinel appears to read the element / pair from
the receiver again after the block, and iterates over the live hash (so it also sees keys added by the block).

`Array#select` re-reads the element in CRuby too (`rb_ary_elt` after `rb_yield`), and Spinel agrees there.

Expected: the same output as CRuby.
