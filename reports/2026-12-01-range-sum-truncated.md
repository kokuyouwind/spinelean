# 下書き: 要素が 2^30 個を超える Range の sum が黙って切り詰められる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階18（2026-12-01）で `Range#sum` を意味論に入れるとき、大きな範囲で CRuby と比べた。
> テスト: `tests/programs/range_sum_huge.rb`（`# spinel-bug:`）。意味論の Spinel モードは、要素が 2^30 個を超える `Range#sum` を対象外にしている。
> 束: T11・優先度: B

---

## `Range#sum` over more than 2**30 elements returns a wrong value

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts (1..3037000499).sum
# CRuby:  4611686016981624750   (fits in int64)
# Spinel: 576460752840294400    (= (1..2**30).sum)
```

`(1..1000000000).sum` is correct, and every range longer than 2**30 elements that we tried returned
576460752840294400, the sum of `1..2**30`. `sp_range_sum_seed` / the seedless path materialize the range with
`sp_range_to_ia` and then sum the array, so the materialization seems to stop at 2**30 elements without an error.

Expected: the same value as CRuby (CRuby uses the closed form for an Integer range), or an error if the range
cannot be materialized.
