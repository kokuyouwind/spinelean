# 下書き: NaN を含む Float の配列の min・max が ArgumentError にならない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階50（2026-12-03）で Integer と Float の混ざった配列の `min`・`max` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: なし（意味論は NaN を含む配列の `min`・`max`・`sort` を対象外にしている）。
> 一覧: `reports/README.md` の束 T18。

---

## `Array#min` / `#max` with NaN do not raise ArgumentError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
nan = 0.0 / 0.0
p [1.0, nan].min   # CRuby: ArgumentError (comparison of Float with Float failed)   Spinel: 1.0
p [nan, 1.0].min   # CRuby: ArgumentError                                            Spinel: NaN
p [1, nan].max     # CRuby: ArgumentError                                            Spinel: ArgumentError
```

When every element is a Float, Spinel returns a value (which depends on the order) instead of raising. With an Integer in the array it
raises like CRuby. This is an edge case, so reporting it as a question may be enough.

Expected: ArgumentError, as in CRuby.
