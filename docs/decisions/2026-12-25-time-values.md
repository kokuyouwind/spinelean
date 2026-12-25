# 値が文面から決まる Time を、代わりのクラスで読む（2026-12-25）

## 決めたこと

組み込みの Time（[2026-12-16-time-utc.md](2026-12-16-time-utc.md)）は UTC と Integer の引数だけで、`strftime`・時差・秒の端数・`Time.new` がない。
読む前の書き換えに `TimePass`（`harness/source_rewrite_time.rb`）を足し、それらを使うファイルの Time を、spinelean の Ruby で書いたクラス
（`harness/library_sources/time.rb`）にする。`Eval.lean` は変えない。

```ruby
Time.new(2024, 2, 29, 0, 0, 0, "+09:00").strftime("%F")
```

```ruby
Time__sr.make([2024, 2, 29, 0, 0, 0, "+09:00"], nil).strftime("%F")
```

代わりのクラスは、エポックからの秒・ナノ秒・ナノ秒より細かい端数があるか・時差を持つ。年月日は整数の計算（先発グレゴリオ暦）で出す。

- 組み込みの Time で足りるファイルは、いままでどおり組み込みの Time で読む
- 組み込みの Time で読めても、動かすと必ず対象外で止まる書き方（`Time.at(1.5)`・`Time.utc` の7つ目の引数・`t + Rational(1, 3)` など）が
  あるファイルは、代わりのクラスで読めればそちらを使う（`TimePass.better?`。`harness/ast.rb` の `read_first`）

## 読むもの

- 作る: `Time.at`（端数・単位・`in:`）、`Time.utc`・`gm`、時差を書いた `Time.new`、`Time.new("2024-12-31 23:59:59Z")`、
  `require "time"` の `Time.iso8601`・`xmlschema`・`parse`（年月日・時分秒・時差がそろった文字列だけ）
- 使う: 取り出し、`+`・`-`・比較・`round`・`floor`・`ceil`、`strftime`（フラグと幅も）、`localtime`・`getlocal`、`to_a`・`deconstruct_keys`、
  `httpdate`・`rfc2822`、`is_a?(Time)`・`when Time`

## 環境で値が変わるものは読まない

- `Time.now`・引数のない `Time.new` があるファイルは、いままでどおり読まない
- （[2026-12-25-time-zone-input.md](2026-12-25-time-zone-input.md) で、環境の時差を入力として読むようにした）ローカル時間の Time（時差のない `Time.new(2024, 1, 1)`・`Time.local`・`Time.at(0)`）は作れるが、年月日・`to_s`・`to_i` など、環境の時差で変わる
  ものを読んだところで対象外で止める

ローカル時間の `strftime("%Z")` も、環境の時差の名前なので対象外で止める。`class Time` が `at`・`utc`・`iso8601` などを定義し直すファイルと、
`require "time"` の値を使うファイルは読まない。

## CRuby と Spinel で違う形は、どちらも対象外で止める

年月日・時差・strftime をランダムに作り、CRuby・Spinel・代わりのクラスを比べて見つけた。どちらかに合わせると、もう一方のモードの定理が誤る。

| 形 | CRuby 4.0.4 | Spinel |
| --- | --- | --- |
| `Time.utc(2000, 16)`・`Time.utc(2000, 1, 32)` など、範囲を大きく外れた値の例外 | `argument out of range` | `mon out of range`・`mday out of range` |
| `Time.utc(2000, 1, 1, 24, 0, 1)` | ArgumentError | 翌日の 0:00:01 |
| `Time.new(1970, 2, 29, 0, 0, 0, "UTC")` | `1970-02-29` のまま表示する | `1970-03-01` |
| `Time.new(2023, 2, 31, 15, 0, 0, "-03:30")` | `2023-01-30 15:00:00 -0330` | `2023-03-03 15:00:00 -0330` |
| `Time.new(2023, 1, 1, 0, 0, 0, "UTC").ctime` | `? Jan  1 00:00:00 2023`（曜日が `?`） | `Sun Jan  1 00:00:00 2023` |
| `strftime("%Y%")` の例外 | `invalid format: %Y%` | `invalid format` |
| `strftime("%1d")`（もとの桁より狭い幅） | `5` | `05` |
| `Time.new(2024, "Feb", 11, 0, 0, 0, in: 3600)` | 2月 | ArgumentError |
| `Integer(t)`・`Array(t)`・`"%d" % t` | `t.to_i`・`t.to_a`・秒の整数 | TypeError・`[t]`・TypeError |
| `Time.new("99999-01-01 00:00:00Z")` | 読む | ArgumentError |

3つ目から5つ目は CRuby の側の不自然な動きで、`Time.new` に UTC か負の時差を渡したときだけ起こる。ほかに、±2^62 秒より遠い時刻、
Float にすると手順の違いが出る遠い時刻、Time どうしの足し算と比較できない値の例外も止める。

## 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 組み込みの Time（`Eval.lean`）に足す | 値の形（`@ns`・`@utc`）が変わり、いまある Time の補題と全体のビルドに広がる |
| `strftime` だけを関数に直す | 時差を持つ値を組み込みの Time で表せないので、`%z` や `+09:00` の年月日が読めない |

## 結果

Spinel のテストのうち Time か乱数を使う 639 本（[2026-12-25-random-uses.md](2026-12-25-random-uses.md) と合わせた数）で、一致 46 → 138、
前に一致していて変わったもの 0、誤った出力 0。

## 残り

- Time を端に持つ範囲（`t1..t2`）。意味論の範囲の端は数と文字列だけ
- `Time.strptime`・`Time.httpdate`・形のゆるい `Time.parse`、`require "date"`（Time の継承は [2026-12-25-time-classes.md](2026-12-25-time-classes.md)）
- `Time.new("…Z", in: "+09:00")` のように時差が2つある形
- 環境の時差と現在時刻を、引数のように外から渡す入力として扱うこと（ユーザーの判断待ち）
