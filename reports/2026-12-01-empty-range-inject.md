# 下書き: 空の Range の `inject { ... }`（初期値なし）が nil ではなく始点を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階19（2026-12-01）で `inject` を意味論に入れるとき、空の Range で CRuby と比べた。
> テスト: `tests/programs/empty_range_inject.rb`（`# spinel-bug:`）。意味論は CRuby と同じく nil を返す（両モード）。
> 束: T12・優先度: B

---

## `Range#inject { ... }` without a seed returns the range's begin for an empty range

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
n = 0
p (5..n).inject { |a, x| a + x }
p (5...5).reduce { |a, x| a + x }
# CRuby:  nil, nil
# Spinel: 5, 5
```

With a seed (`(5..n).inject(1) { ... }`) both return the seed. An empty Array (`[].inject { ... }`) returns nil
in both.

`builtins/enumerable.rb` implements the seedless block form as `acc = first`, then skips the first element of
`each`. `Range#first` (without an argument) returns `begin` even when the range is empty, so `acc` starts as 5 and
`each` yields nothing. CRuby's `inject_i` starts from "no value yet" and returns nil when nothing is yielded.

Expected: nil, the same as CRuby.
