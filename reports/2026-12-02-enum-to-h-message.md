# 下書き: include Enumerable したクラスの to_h の、要素の誤りのメッセージが CRuby と違う

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階45（残りの Enumerable）の差分テストを書いたときに見つけた。
> テスト: `tests/programs/enum_more_spinel_bugs.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T15。

---

## `Enumerable#to_h` error messages follow the old `Array#to_h` wording

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
class One
  include Enumerable
  def each
    yield 1
    self
  end
end
begin
  One.new.to_h { |i| nil }
rescue TypeError => e
  puts e.message
end
begin
  One.new.to_h { |i| [i] }
rescue ArgumentError => e
  puts e.message
end
# CRuby:  wrong element type nil (expected array)
#         element has wrong array length (expected 2, was 1)
# Spinel: wrong element type NilClass at 0 (expected array)
#         wrong array length at 0 (expected 2, was 1)
```

The exception classes match. CRuby's `Enumerable#to_h` goes through `rb_hash_set_pair`, which does not print the
index and writes `nil` / `true` / `false` by name (`rb_builtin_class_name`). Spinel uses the wording of `Array#to_h`
(which does have `at 0`). Low priority: only the message differs.

> 段階46（2026-12-02）の追記: 組み込みの Range の `to_h`（ブロックつき）でも同じメッセージの違いが出る
> （`(1..3).to_h { |x| x }` が Spinel では `wrong element type Integer at 0 (expected array)`）。
> テスト: `tests/programs/builtin_enum_to_h_message.rb`。
