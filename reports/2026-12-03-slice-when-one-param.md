# 下書き: 引数が1つのブロックを渡した slice_when・chunk_while が NoMethodError

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階48（2026-12-03）で `chunk_while`・`slice_when` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_slice_when_one_param.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T17。

---

## `slice_when` / `chunk_while` with a one-parameter block raises NoMethodError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p [1, 2, 3].slice_when { |a| a.odd? }.to_a
# CRuby:  [[1], [2, 3]]
# Spinel: undefined method 'slice_when' for an instance of Array (NoMethodError)

p [1, 2, 3].chunk_while { |a| a.odd? }.to_a
# CRuby:  [[1, 2], [3]]
# Spinel: undefined method 'chunk_while' for an instance of Array (NoMethodError)
```

The program compiles, and the error is raised at run time. CRuby calls the block with two values (the previous element and the
current one); a block with one parameter receives only the previous element. This is an unusual way to write it, so reporting it as
a question may be enough.

Expected: the same result as CRuby, or a compile-time refusal.
