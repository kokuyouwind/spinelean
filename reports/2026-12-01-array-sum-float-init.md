# 下書き: Float の初期値を渡した `Array#sum` を、CRuby は補正なしで足すが Spinel は補正つきで足す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階20（2026-12-01）で Float の `sum`（Kahan-Babuska の補正）を意味論に入れるとき、CRuby と比べた。
> テスト: `tests/programs/float_sum_init.rb`（`# known-diff: spinel-array-sum-float-init`、`# lean-out-of-model: spinel`）。
> 分類: CRuby の中でも `Array#sum` と `Enumerable#sum` で振る舞いが違う（CRuby 固有の挙動に近い）。Spinel のバグとして出すかは要判断。
> 意味論は CRuby モードで CRuby どおり（補正なし）、Spinel モードでは対象外にした。
> 束: T12・優先度: C

---

## `Array#sum` with a Float initial value is compensated, unlike CRuby

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts [0.1, 0.2, 0.3].sum(0.0)
puts [1e100, 1.0, -1e100].sum(0.0)
puts [1, 2, 3].sum(0.0) { |x| x * 0.1 }
# CRuby:  0.6000000000000001, 0.0, 0.6000000000000001
# Spinel: 0.6, 1.0, 0.6
```

Without an initial value (`[0.1, 0.2, 0.3].sum`), both CRuby and Spinel use Kahan-Babuska summation and print 0.6.

In CRuby, `rb_ary_sum` (array.c) only takes the compensated path when the initial value is an Integer (or a
Rational): a Float initial value goes to `init_is_a_value`, which adds the elements with plain `+`.
`Enumerable#sum` (enum.c) does compensate from a Float initial value (`(1..3).sum(0.0) { |x| x * 0.1 }` and
`{1 => 0.1, ...}.sum(0.0) { |k, v| v }` agree between CRuby and Spinel).

Expected (to match CRuby): `Array#sum` with a Float initial value adds with plain `+`.
