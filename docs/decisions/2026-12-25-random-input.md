# 乱数の値を、外から渡す入力から作る（2026-12-25）

## 決めたこと

[2026-12-25-random-uses.md](2026-12-25-random-uses.md) では、どの値が出ても同じ結果になる使い方だけを読んでいた。値で結果が変わりうる使い方も、
標準入力や時差（[2026-12-25-time-zone-input.md](2026-12-25-time-zone-input.md)）と同じ形で、値のもとを外の入力にして読む。

- `ProgramInput` に `random : List Nat`（既定は空）を足す。乱数を使うプログラムは、最初の文の前で定数 `$%random` にこの列を置く
- 書き換え `RandomDrawPass`（`harness/source_rewrite_random_draws.rb`）が、`rand`・`srand`・`Random`・`shuffle`・`shuffle!`・`sample` を、
  列の先頭から整数を取り出す代わりの定義（`harness/library_sources/random.rb`）にする
- 列が足りなければ対象外で止まる
- どの値が出ても同じ結果だと文面から言えるファイルは、いままでどおり列を使わずに読む

`Eval.lean` と、いまある定理の主張は変えていない。

| 書き方 | 取り出した整数 x からの値 |
| --- | --- |
| `rand(n)`・`Random.rand(n)`・`r.rand(n)` | `x % n` |
| `rand(a..b)`（整数） | `a + x % (b - a + 1)` |
| `rand` | `x % 2^53 / 2^53` |
| `r.rand(1.5)`・`r.rand(a...b)`（小数） | 上の値に幅をかけて `a` を足す |
| `r.rand(a..b)`（小数） | `x % (2^53 + 1) / 2^53` に幅をかけて `a` を足す |
| `xs.shuffle`（n 個） | n - 1 個の整数で、前から順に、残りのどれと入れ替えるかを決める |
| `xs.sample(k)` | 同じ並べ替えの最初の k 個 |

どの式でも、本物の乱数が出しうる値にはそれを作る整数がある。すべての列についての定理は、どの乱数でも成り立つことを言う。

## 種を渡した乱数

`Random.new(42).rand(100)` は CRuby で 51、Spinel で 99 になるので、種から値は決めない。ただし、同じ種から同じ順に同じ取り出し方をすれば、
どちらでも同じ値になる。`Random.new(42).rand(9) == Random.new(42).rand(9)` を正しく `true` にするため、種ごとに、いままでの取り出し方を木の節で覚え、
同じ道をたどったときは前と同じ整数を使う。

取り出し方が1つでも違えば、値の間の関係は何も使わない。たとえば `Random.new(42).rand(100)` と `Random.new(42).rand(10)` には、別の整数を使う。

## 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 種ごとに整数の列を1つ持ち、先頭から取り出す | 種 42 の `rand(100) % 10 == rand(10)` が、どの列でも `true` になる。本物では成り立たないので、誤った定理が示せてしまう |
| 種を渡した乱数は、毎回別の値にする | `Random.new(42).rand == Random.new(42).rand` が `false` になる列がある。本物では起きない値の組だけが増えて、示せる定理が減る |
| CRuby の列を写す | Spinel モードの定理が誤る |

## 罠

- 値が1通りしかない取り出し方（`rand(1)`・`rand(4..4)`・`[x].shuffle`・`bytes(0)`）は、CRuby でも Spinel でも列を進めない。覚える道にも入れない
- `srand(7); xs.sample(3)` と `xs.sample(3, random: Random.new(7))` は、CRuby では同じ、Spinel では違う。別の取り出し方として扱う
- `rand(nil)` は CRuby と Spinel で違うので、対象外で止める
- 乱数の値で出力が変わるプログラムは、CRuby や Spinel とは比べられない。差分テストは、列を書いていないプログラムを2つの列で動かし、
  出力が違えば不一致にする（`run_lean_input`）
- `(-Float::INFINITY).rationalize` を使うファイルは読まない。意味論の例外のメッセージが誤っている（`Eval.lean` の直しを待つ）

## 確かめたこと

- `harness/random_value_check.rb`: 乱数の値をそのまま出力するプログラムを作り、CRuby の本物の乱数で動かす。出た値を整数の列に直して
  （`harness/random_record.rb`）意味論に渡し、出力と、列をちょうど使い切ることを見る
- `tests/programs/random_seeds.rb`: 同じ種の性質を、Spinel の本物の乱数でも見る
- 乱数を使う Spinel のテスト 257 本で、一致が 28 本から 47 本に増え、減ったものはない

## 定理

`lean/SpinelSem/Specs/RandomDeal.lean`。`program_output_input`: 4枚のカードの 24 通りの混ぜ方のどれでも、2枚ずつ配った手札に抜けも重なりもない。

列を変数のままにしなかったのは、整数の計算のたびに int64 に収まるかを調べるため、値が変数ではカーネルの計算が進まないから。
