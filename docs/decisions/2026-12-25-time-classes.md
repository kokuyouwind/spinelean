# Time を継承したクラスと、値として渡す Time を読む（2026-12-25）

代わりの Time（[2026-12-25-time-values.md](2026-12-25-time-values.md)）は、`Time.at(…)` のように Time と書いた呼び出しだけを関数に直していた。
`class Stamp < Time`、`[Time, Stamp].each { |k| k.at(0) }`、`class Time` の中の `def self.epoch = at(0)` は、どのクラスの Time を作るかが
動いてから決まるので読めなかった。

## 決めたこと

`harness/source_rewrite_time_classes.rb`（TimeClassPass）が、こういうファイルでは `Time` をどこでも代わりのクラス `Time__sr_v` にし、`at`・`now`・`utc` などを
そのクラスの関数として持たせる。継承・super・クラスの値からの呼び出しはふつうのクラスと同じ形になり、後の段が読む。TimePass で読めるファイルの読み方は変えない。

| 書き方 | 書き換えた後 |
| --- | --- |
| `class Stamp < Time` | `class Stamp < Time__sr_v` |
| `k.at(5)` | そのまま。`Time__sr_v.at` か `Stamp.at` が動き、`self` のクラスのオブジェクトを作る |
| `Stamp.at(0, in: "UTC")` | `Stamp.__sr_time_zoned_at([0], "UTC")` |
| `k.at(0, in: "UTC")`（k がわからない） | `Time__sr.zoned_at(k, [0], "UTC")`。k がこのファイルの Time のクラスでなければ対象外で止める |
| Time を継承したクラスの `def initialize` | `def __sr_time_init`。`at`・`utc`・`now` は initialize を呼ばず、`new` だけが呼ぶ |
| `p k`・`k.name`・`"#{k}"` | 文字列にしてから、代わりのクラスの名前を `Time` に戻す |

CRuby 4.0.4 で測って合わせたこと:

- `t + 1`・`t - 1`・`round`・`floor`・`ceil`・`Time.at(t)` は、t が継承したクラスでも Time を返す
- `getutc`・`getlocal` は継承したクラスのオブジェクトを返すが、インスタンス変数は写さない。`dup`・`clone` は写す
- 継承したクラスが `hour` や `to_i` を定義し直しても、Time のほかのメソッド（`strftime`・`inspect` など）の答えは変わらない。代わりのクラスの中の
  呼び出しは、定義し直された名前だけ、別の名前（`__sr_time_own_hour`）で入れた元のメソッドに向ける
- 継承したクラスは自分の `@n` を持てる。代わりのクラスの変数は `@__sr_n` などにして、ぶつからないようにする

## 読まないもの

- `Marshal`・`method_missing`（Time か Object に書いたもの）・`allocate`・`const_get` など、代わりのクラスの作りが見えるもの
- 自作の `Time.new`、`def class`・`def dup`、`initialize` のキーワード引数とブロック、モジュールに書いた `initialize`
- `require "time"` の `strptime`・`httpdate` など（TimePass と同じ）
- 開き直しの `class Time` が、継承したクラスを使った後にあり、途中の文を越えてまとめられないもの

## 一緒に直したこと

- **前からの誤り**: `class Object; def between?` のように、Comparable・Enumerable にもある名前を Object に足すと、`include Comparable` したこのファイルのクラスでも
  Object のメソッドを呼んでいた。Ruby では Comparable が先に見つかる（`tests/programs/comparable_before_object.rb`）
- **前からの誤り**: `Hash#sum` のブロックの中でまだ渡していない組を消しても、その組を渡していた。`+` を定義したクラスがあるファイルだけで起きる
  （書き換えた sum が、先に Hash を配列に写していた）
- **前からの誤り**: 代わりの Time を使うファイルが `class Integer; def +(o) = …` のように組み込みの計算を定義し直すと、代わりのクラスの中の計算まで変わっていた。
  そういうファイルでは代わりの Time を使わない。`Rational(t)` も TypeError になっていたので、対象外で止める
- `class << self` を持つファイルで、`dup` の書き換えなどを使わなかったのは、正規表現の空白の扱いの誤りだった。`class << 自分でないもの` だけを断るようにした

## 選ばなかった案

| 案 | 選ばなかった理由 |
| --- | --- |
| いつもこの形にして、TimePass をなくす | 今まで読めていたファイルの生成物が変わり、`Time.at` の呼び出しが1段深くなる |
| 作る関数にクラスを渡す（`Time__sr.at(k, 0)`） | クラスが自分で定義した `at` や super を、書き換えの側で選び直すことになる |

## 結果

Spinel のテストのうち Time か Process を使う 853 本で、一致 128 → 157、前に一致していて変わったもの 0、誤った出力 0。
`class <<` か Object の開き直しがあり、Time を使わない 981 本では、読んだ結果が変わったのは1本（`frozen_empty_hash_copy_store.rb`。一致のまま）。

## 残り

- Object や Array の継承のように、Time のほかの理由で読めないもの
- `[Time, Rules].each { |k| k.at(1) }` のように、モジュールを値として混ぜるもの
- `class Time; def self.new(*a) = …`
