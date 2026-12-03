# 下書き: Hash#chunk（Enumerable#chunk）が NoMethodError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階60（2026-12-03）で、組み込みのコレクションの `chunk` を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_hash_chunk.rb`。
> 一覧: `reports/README.md` の束 T20。

---

## `Hash#chunk` raises NoMethodError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
h = { "a" => 1, "b" => 1, "c" => 2 }
h.chunk { |k, v| v }.each { |v, pairs| puts "#{v} #{pairs.map { |k, _| k }.join}" }
# CRuby:
#   1 ab
#   2 c
# Spinel: undefined method 'chunk' for an instance of Hash (NoMethodError)
```

`Hash` includes `Enumerable`, so `chunk` passes the `[key, value]` pairs in order. `Array#chunk` and `Range#chunk` work in Spinel.

Expected: the same output as CRuby.
