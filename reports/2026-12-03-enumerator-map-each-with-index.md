# 下書き: map の Enumerator の each_with_index が NoMethodError

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階50（2026-12-03）で Enumerator を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: なし（意味論はこの形を対象外にしている。ブロックの値を使う Enumerator の each・each_with_index）。
> 一覧: `reports/README.md` の束 T18。

---

## `ary.map.each_with_index { ... }` raises NoMethodError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
r = [5, 6].map.each_with_index { |x, i| x * i }
p r
# CRuby:  [0, 6]
# Spinel: undefined method 'each_with_index' for unknown (NoMethodError)
```

The program compiles, and the error is raised at run time. `ary.map.with_index { |x, i| ... }` and `ary.each_with_index.map { ... }`
work and give the same result as CRuby, so `map.with_index` is a workaround.

Expected: the same result as CRuby, or a compile-time refusal.
