# 下書き: include Enumerable したクラスの each_slice・each_cons で、ブロックの break の値が捨てられる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階45（残りの Enumerable）の差分テストを書いたときに見つけた。
> テスト: `tests/programs/enum_more_spinel_bugs.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T15（ユーザーのクラスの Enumerable の打ち切り）。

---

## `break v` in the block of `each_slice` / `each_cons` on a user Enumerable returns the receiver instead of `v`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
class Two
  include Enumerable
  def each
    yield 1
    yield 2
    self
  end
end
p Two.new.each_slice(1) { |s| break s }
p Two.new.each_cons(1) { |s| break s }
# CRuby:  [1]
#         [1]
# Spinel: #<Two:0x...>
#         #<Two:0x...>
```

`break v` should make the whole `each_slice` / `each_cons` call return `v`. Spinel returns the receiver (the normal
result), so the value is lost. `[1, 2].each_slice(1) { |s| break s }` on an Array works, and `break` in the block of
`reverse_each`, `flat_map`, `min_by`, `sort_by` and `group_by` on the same class returns the value (but see
`2026-12-02-enumerable-each-not-stopped.md`: `each` still runs to the end first).

Related: `Two.new.uniq { |s| break s }` is refused at compile time (`unsupported expression: node ... (BreakNode)`).
