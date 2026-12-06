# 下書き: Hash#map・sum のブロックで新しいキーを足しても RuntimeError にならない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階18（2026-12-01）で Hash の `map`・`sum` を意味論に入れるとき、`each` と同じ
> 「繰り返しの中で新しいキーを足すと RuntimeError」が成り立つかを CRuby と Spinel で比べた（`each` は段階17で一致を確認済み）。
> テスト: `tests/programs/hash_map_add_key.rb`（`# spinel-bug:`）。
> 束: T10・優先度: B

---

## Adding a key inside `Hash#map` / `Hash#sum` does not raise

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = {1 => 2}
h.map { |k, v| h[5] = 1 }
puts h.size
# CRuby:  can't add a new key into hash during iteration (RuntimeError)
# Spinel: prints 2
```

The same happens with `h.sum { |k, v| h[5] = 1; 0 }`. `Hash#each` raises `RuntimeError` in Spinel as in CRuby,
so only the Enumerable methods that iterate with `each` (`map`, `sum`) are affected.

Expected: `RuntimeError` as in CRuby (Enumerable#map / #sum call `Hash#each`).
