# 下書き: Array#zip がブロックの中での引数の配列の書き換えを見てしまう

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階47（2026-12-02）で `zip` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_zip_arg_copy.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T10。

---

## `Array#zip` with a block reads the argument arrays live

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
b = [4, 5, 6]
[1, 2, 3].zip(b) { |x, y| b[2] = 9; p [x, y] }
# CRuby:  [1, 4] [2, 5] [3, 6]
# Spinel: [1, 4] [2, 5] [3, 9]

a = [1, 2]
b = [4, 5, 6]
a.zip(b) { |x, y| a << 7 if a.size < 3; p [x, y] }
# CRuby:  [1, 4] [2, 5] [7, nil]
# Spinel: [1, 4] [2, 5] [7, 6]
```

CRuby's `rb_ary_zip` first copies each argument with `take_items(argv[i], len)` (`rb_ary_subseq(arg, 0, len)`, where `len` is the
receiver's length at the start), and then reads the copies. So changes to an argument array inside the block are not seen, and
elements past the original length are `nil` even if the receiver grows. Spinel reads the argument arrays as they are at each
iteration.

Expected: the same output as CRuby (copy the first `len` elements of each argument before iterating).
