# 下書き: map の Enumerator の StopIteration#result が、要素の配列になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階51（2026-12-03）で `loop` と `next` を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_stop_iteration_result_map.rb`（段階56 で意味論が StopIteration#result を持つようになったので足した。
> 段階56 で `select` の Enumerator も同じく違うことを確かめた）。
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

s = [1, 2].select
p(loop { s.next })   # CRuby: []   Spinel: [1, 2]
```

`loop` returns `StopIteration#result`, which is the return value of the iterated method. For `map`, CRuby collects the values that
`next` passed back to the block (`nil` each time), so the result is `[nil, nil]`; `select` keeps no element, so `[]`.
Spinel returns the elements in both cases. For `each`
(`[1, 2, 3]`) and `times` (`3`) the results agree. This is an edge case, so reporting it as a question may be enough.

Expected: `[nil, nil]` and `[]`, as in CRuby.
