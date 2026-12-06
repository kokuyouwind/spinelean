# 下書き: Hash リテラルの値の呼び出しの最初の引数が、キーより先に評価される

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テストで「未分類」として残った 502 番シードの 75 番と 504 番シードの 18 番（`--builtins`。どちらも評価順で出力の順番が違う）。
> 段階36 で縮小して原因を絞った。ファザーは `harness/fuzz.rb` の `KNOWN_BUGS` の `hash-literal-value-call-before-key` に分類する。
> テスト: `tests/programs/spinel_bug_hash_literal_order.rb`（`# spinel-bug:`）。
> 束: T8・優先度: B

---

## In a Hash literal, the first argument of a value's method call is evaluated before the key

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def m0(a, b, c)
  a
end
h = {p(1) => m0(p(2), 7, p(3))}
# CRuby:  1 2 3
# Spinel: 2 1 3
```

Needs at least two arguments with side effects in the value's call (`m0(p(2), 7, 0)` is in order). With an earlier pair that prints,
the earlier pair still runs first (`{1 => p(0), p(1) => m0(p(2), 7, p(3))}` prints `0 2 1 3`).
The same expression in an Array literal (`[p(1), m0(p(2), 7, p(3))]`) or as nested call arguments is in order.
This looks like the same family as `reports/2026-11-29-call-argument-evaluation-order.md` (the generated C hoists some argument
into a temporary before the key expression is evaluated).
