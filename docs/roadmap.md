# 今後の計画（spinelean の Ruby）

[English](roadmap.en.md) | 日本語

2026-12-20 時点の計画。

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
| L1 | Symbol・定数・多重代入・`raise` / `rescue`（`else`・`ensure`・`retry`）・`is_a?`・既定値つきの引数・継承・組み込みクラスを開く構文・Struct・Data・module の include・`def self.f`・`M::K`・Comparable・Enumerable・Enumerator・`step`・`format`、可変長引数 `*r`・代入のメソッド `def x=(v)`・パターンマッチ `case/in`・`catch` / `throw` | 到達。キーワード引数と `*` を使う多重代入は、読む前に書き換える（呼び出し先が決まらない形は残る） |
| L2 | ビット演算・バイナリ String・`bytes` / `pack`・変更可能な String | 到達。String は UTF-8 と、壊れた UTF-8・ASCII-8BIT のバイト列を持ち、Spinel モードの Bignum と `Marshal.dump` / `load` も入れた（`pack` は意味論にない） |
| L3 | 入出力・正規表現・スレッド・メタプログラミング | 一部を入れた: 正規表現と MatchData、StringIO、`Thread::Mutex`・`Thread::Queue`、`respond_to?`・`__send__`・`method(:name)`。`ARGV`・標準入力（`gets` など）・`ENV` は、任意の入力について証明できる。ほかの外の入力（`File`・`system`・`Time.now`）は引数にする設計の判断が要るので、まだ入れていない。Fiber は、`Fiber.yield` が本体に直接書いてある形だけを読む。Thread は、どの順に切り替わっても結果が同じだと文面から言えるファイルだけを読む |

組み込みクラスを開く構文（`class Integer; def gcd(other) ... end; end`）は L1 に入れた。
Spinel 自身が `builtins/*.rb` をこの構文で書いているので、網羅の対象になる。

### 次に足すもの

`make coverage` で「読めない」の理由として多いものから選ぶ。2026-12-23 時点で多いのは次のとおり。

- 引数の形: キーワード引数を受け取るメソッドへの、呼び出し先が決まらないキーワード引数、呼び出す所が文面から決まらない proc の既定引数・キーワード引数、組み込みのメソッドに渡すキーワード引数のうち `random:`・`in:`・`buffer:` など
- 組み込みのクラスを継承・再オープンする形
- `$!` など Ruby があらかじめ定めるグローバル変数、識別子の形でない Symbol（`:+` など）
- 外の入力（`File`・`Time.now`・`require` するライブラリ）。設計の判断が要る。`ARGV`・標準入力・`ENV` は任意の入力について証明できる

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
| Observable | Spinel `packages/observer` | `notify_observers` は `changed` でなければ誰にも通知せず、`changed` なら `add_observer` した順に1回ずつ通知する。通知の途中では、順番の前に外された観測する側は飛ばし、書き換えた呼ぶメソッドを呼び、新しく登録すると CRuby と同じく RuntimeError で通知が止まる、という仕様も示した。`tests/programs/observable.rb`・`Specs/Observable.lean` |
| バイト単位の切り詰め | 書き下ろし（`byteslice` と `valid_encoding?`） | 正しい UTF-8 の `s` と 0 以上の整数 `n`（Spinel モードでは int64 の範囲）について、`truncate_bytes(s, n)` は `s` の先頭 `n` バイト以内でいちばん長い正しい UTF-8 を返す（エンコーディングのエラーが起きない）。`tests/programs/byte_truncate.rb`・`Specs/ByteTruncate.lean` |
| Marshal による深いコピー | 書き下ろし（`Marshal.load(Marshal.dump(xs))`） | 範囲に収まる Integer の配列なら、`deep_copy(xs)` は中身の等しい別の配列を返し、元の配列を変えない。`tests/programs/marshal_deep_copy.rb`・`Specs/MarshalDeepCopy.lean` |
| Bignum の分解 | 書き下ろし | どの整数 `x` でも、どちらのモードでも `hi(x)`・`lo(x)` は `2 ** 64` で床除算した商と余りで、`join(hi(x), lo(x))` は `x` に戻る（Spinel モードで int64 を超えても CRuby と同じ）。`tests/programs/bignum_limbs.rb`・`Specs/BignumLimbs.lean` |
| パターンマッチ | 書き下ろし（`case/in`） | `area` は `[:circle, r]`・`[:rect, w, h]` のパターンごとの面積を返し、図形でない値では 0。`tests/programs/pattern_area.rb`・`Specs/PatternArea.lean` |
| Enumerable と Enumerator | Spinel `builtins/enumerable.rb` ほか | `each` の仕様から `sum`・`count`・`find`・`any?`・`all?`・`none?`・`uniq`・`tally`・`group_by`・`chunk`・`chunk_while`・`slice_when` などの仕様を導く一般の補題と、Enumerator をつないだときの仕様。`Specs/ScoreCard.lean`・`Specs/ChunkMap.lean` ほか |

### 候補

| 題材 | 出どころ | 証明したい性質 | 必要なライン |
| --- | --- | --- | --- |
| shellwords | CRuby の `lib/shellwords.rb` | `shellsplit(shelljoin(xs)) == xs` | 正規表現は意味論に入れた。`shellsplit` が使う `\G`・アトミックグループ `(?>...)`・ブロックつきの `scan`・`gsub!` が意味論に収まるかを確かめる |

## 実証の進め方

- 機能を足す変更とは分ける。ラインの完了条件には入れない
- 題材は実物から写して `tests/programs/` に置き、出典（ファイルとコミット）とライセンスを書く。
  `bin/spinelean add` で定理の対象にし、仕様は `Specs/<Module>.lean` の「メソッドの仕様」より下に書く
- 写すときに書き換えた箇所（レシーバを引数にする、など）はファイルの先頭に書く。書き換えは意味を変えない範囲にする
- 写した題材が CRuby と Spinel で違う結果になったら、差分テストの不一致と同じように分類する
