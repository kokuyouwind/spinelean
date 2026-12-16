# 今後の計画（spinelean の Ruby）

[English](roadmap.en.md) | 日本語

2026-12-07 時点の計画。

## 目的

**Spinel で書ける Ruby コードをできるかぎり spinelean で拾い、そのコードについて Lean で証明を書けるようにする。**
そのために spinelean の Ruby を、Spinel が扱う Ruby の文法要素を網羅するところまで広げる
（docs/decisions/2026-12-05-oss-name-purpose.md）。

進み具合は、人手で選んでいないプログラム群（Spinel のテストと CRuby の bootstraptest）のうち拾える件数で測る
（`make coverage`。結果は [docs/coverage/](coverage/)）。
証明は、意味論の上で実用的な性質を示せることの実証として扱う。

## ライン

| ライン | 中身 | 状態 |
| --- | --- | --- |
| L0 | Integer・Float・ASCII の String・Array・Hash・Range・ブロック・Proc・継承なしのクラス・return・よく使う組み込み | 到達 |
| L1 | Symbol・定数・多重代入・`raise` / `rescue`（`else`・`ensure`・`retry`）・`is_a?`・既定値つきの引数・継承・組み込みクラスを開く構文・Struct・Data・module の include・`def self.f`・`M::K`・Comparable・Enumerable・Enumerator・`step`・`format` | 当初の項目は到達。引数の形などの残りを足している（下の「次に足すもの」） |
| L2 | ビット演算・バイナリ String・`bytes` / `pack`・変更可能な String | まだ |
| L3 | 入出力・正規表現・スレッド・メタプログラミング | 意味論に入れない |

組み込みクラスを開く構文（`class Integer; def gcd(other) ... end; end`）は L1 に入れた。
Spinel 自身が `builtins/*.rb` をこの構文で書いているので、網羅の対象になる。

### 次に足すもの

`make coverage` で「読めない」の理由として多いものから選ぶ。2026-12-07 時点で多いのは次のとおり。

- 引数の形: rest（`*args`）・キーワード引数・`*` を使う多重代入・呼び出しの splat
- よく使う組み込み: `nil?`・`dup`・`class`・`**`
- module の本体の `include`、`Float::INFINITY` などの組み込みの定数
- 単項の `+`（`+"..."`。変更可能な String とあわせて L2 で扱う）

## 実証

題材は、Spinel や CRuby が実際に Ruby で書いている組み込み機能とライブラリから選ぶ。

### 証明済み

| 題材 | 出どころ | 証明した性質 |
| --- | --- | --- |
| `Integer#times` | CRuby 4.0.4 `numeric.rb` | 意味論の組み込みの `times` と、この Ruby の定義はどんなブロックでも一致する（`break`・`next`・例外・出力を含む）。`tests/programs/int_times.rb`・`Specs/IntTimes.lean` |
| `Integer#to_s(base)` と `String#to_i(base)` | Spinel では C の実装。Ruby で書き直した | `to_s` の結果は base 進の数字だけで、先頭に 0 がつかない。`to_i(to_s(n, b), b) = n`。`tests/programs/int_base.rb`・`Specs/IntBase.lean` |
| 暦の計算 | Spinel `packages/date`（ruby/date の pure Ruby 版） | 通日と、有効な年月日（グレゴリオ暦）の往復。`tests/programs/date_jd.rb`・`Specs/DateJd.lean` |
| `Integer#gcd`・`Integer#lcm` | Spinel `builtins/integer.rb` | 組み込みクラスを開く構文のままで、任意の Integer で `Int.gcd`・`Int.lcm` と同じ。Integer でない引数では TypeError。`tests/programs/int_gcd_open.rb`・`Specs/IntGcdOpen.lean` |
| Comparable | Spinel `builtins/comparable.rb` | `<=>` が整数を返すクラスで、`clamp` と `between?` の一般の仕様。`Specs/MoneyClamp.lean` |
| `Integer#ceildiv`・`bit_length`・`digits` | Spinel `builtins/integer.rb` | 組み込みクラスを開く構文のままで、`ceildiv`・`bit_length` は意味論の組み込みと同じ結果（名前は `ceildiv_r`・`bit_length_r` に変えた）。b > 0 なら `b·(q−1) < a ≤ b·q`、n > 0 なら `2^(r−1) ≤ n < 2^r`、`digits` の各桁は base 未満で `Σ dᵢ·baseⁱ = n`、0 は `[0]`、負の数は Math::DomainError。`tests/programs/int_digits_open.rb`・`Specs/IntDigitsOpen.lean` |
| Enumerator の helper | Spinel `builtins/enumerator.rb` | Spinel が `break` するブロックの Enumerator の呼び出しを書き換える先の `__enumw_*`。受け手が配列なら、`__enumw_each_entry(xs)` はどんなブロックでも `xs.each` と同じ結果（`break`・例外・出力・ヒープを含む）。`__enumw_map`・`select`・`reject` は状態を変えないブロックで組み込みの `map`・`select`・`reject` と同じ。`tests/programs/enumw_helpers.rb`・`Specs/EnumwHelpers.lean` |
| Set | Spinel `packages/set/set.rb` | 配列で持つ核を `ArySet` の名前で写した。要素は Integer・String・Symbol・nil・true・false（混ぜてよい）で、`include?` は所属の判定、`delete` は `filter`、和・積・差は重複のない配列で所属の法則（`∨`・`∧`・`∧ ¬`）を満たす。組み込みの `Array#delete_if` の一般の仕様も足した。`tests/programs/ary_set.rb`・`Specs/ArySet.lean` |
| IPAddr の核 | Spinel `packages/ipaddr`（ruby/ipaddr 1.2.8） | IPv4 の枝を `Ip4Addr` の名前で写した。ネットワーク `ip4(a).mask(p)` がホスト `ip4(x)` を含むのは `x & mask == net`（上の p 桁が等しい）とき。`mask(p)` の結果は上の p 桁を残したアドレスと長さ p のマスクで、その `prefix` は p。範囲の外のアドレスは ArgumentError。`tests/programs/ip4_addr.rb`・`Specs/Ip4Addr.lean` |
| IPAddr の IPv6 | Spinel `packages/ipaddr`（ruby/ipaddr 1.2.8） | IPv6 の枝を `Ip6Addr` の名前で写した。2^64 を超えるアドレス（CRuby モード）でも IPv4 と同じ `include?` の性質（`x >> (128 − p) == a >> (128 − p)`）、`mask(p)` の `prefix` は p。`ipv4_mapped?` は `::ffff:0:0/96` に含まれることと同じ。Spinel も CRuby と同じ結果（int64 を超える整数リテラルは Bignum）。`tests/programs/ip6_addr.rb`・`Specs/Ip6Addr.lean` |
| Enumerable と Enumerator | Spinel `builtins/enumerable.rb` ほか | `each` の仕様から `sum`・`count`・`find`・`any?`・`all?`・`none?`・`uniq`・`tally`・`group_by`・`chunk`・`chunk_while`・`slice_when` などの仕様を導く一般の補題と、Enumerator をつないだときの仕様。`Specs/ScoreCard.lean`・`Specs/ChunkMap.lean` ほか |

### 候補

| 題材 | 出どころ | 証明したい性質 | 必要なライン |
| --- | --- | --- | --- |
| Observable | Spinel `packages/observer` | `notify_observers` は `changed` のときだけ、`add_observer` した順に1回ずつ通知し、通知のあとは `changed?` が偽 | オブジェクトのキー（ヒープのオブジェクト）・`respond_to?`・`defined?(@x)`・`__send__`・モジュールのインスタンス変数は意味論に入れた（docs/decisions/2026-12-16-object-introspect.md）。残りは可変長引数 `*arg`（定義と呼び出し）と代入のメソッドの `def`（`def price=(v)`）。観測する側は値オブジェクトだとキーにできない |

shellwords・uri・time などは本体が正規表現を使う（L3）ので、実証の対象にしない。

## 実証の進め方

- 機能を足す変更とは分ける。ラインの完了条件には入れない
- 題材は実物から写して `tests/programs/` に置き、出典（ファイルとコミット）とライセンスを書く。
  `bin/spinelean add` で定理の対象にし、仕様は `Specs/<Module>.lean` の「メソッドの仕様」より下に書く
- 写すときに書き換えた箇所（レシーバを引数にする、など）はファイルの先頭に書く。書き換えは意味を変えない範囲にする
- 写した題材が CRuby と Spinel で違う結果になったら、差分テストの不一致と同じように分類する
