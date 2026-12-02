# 下書き: map の Enumerator の StopIteration#result が、要素の配列になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階51（2026-12-03）で `loop` と `next` を CRuby と Spinel で比べた。
> テスト: なし（意味論は StopIteration#result を持たず、値を使う位置の `loop` が StopIteration で終わる形を対象外にしている）。
> 一覧: `reports/README.md` の束 T19。

---

## `StopIteration#result` of `ary.map.next` differs

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
m = [1, 2].map
z = loop do
  m.next
end
p z   # CRuby: [nil, nil]   Spinel: [1, 2]
```

`loop` returns `StopIteration#result`, which is the return value of the iterated method. For `map`, CRuby collects the values that
`next` passed back to the block (`nil` each time), so the result is `[nil, nil]`. Spinel returns the elements. For `each`
(`[1, 2, 3]`) and `times` (`3`) the results agree. This is an edge case, so reporting it as a question may be enough.

Expected: `[nil, nil]`, as in CRuby.
