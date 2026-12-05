# 今後の計画（spinelean の Ruby）

2026-12-02 時点の計画です。決めた経緯は docs/decisions/2026-12-02-roadmap-demos.md。

## 目的

**Spinel で書ける Ruby のコードをできるかぎり spinelean で拾い、そのコードに Lean で証明を書けるようにする。**
そのために spinelean の Ruby を、Spinel が扱う Ruby の文法要素を網羅するところまで広げます。計画の目標はこれ1つです
（2026-12-05 にツールの目的として明記した。docs/decisions/2026-12-05-oss-name-purpose.md）。
進み具合は、手で選んでいないプログラム（Spinel のテストと CRuby の bootstraptest）のうち拾える件数で見ます（`make coverage`、結果は docs/coverage/）。
証明は、その途中で「意味論の上で実用的な性質が証明できる」ことを示す題材（実証）として扱います。
実証のためにライン（下の L0〜L3）の順番や中身を変えることはしません。あるラインを越えたら、そのラインで書けるようになった
実物の Ruby のコードを題材にして、決めておいた性質を証明します。

## ライン

| ライン | 中身 | 状態 |
| --- | --- | --- |
| L0 | Integer・Float・ASCII の String・Array・Hash・Range・ブロック・Proc・継承なしのクラス・return・よく使う組み込み（段階0〜36） | 到達 |
| L1 | Symbol・定数・多重代入（段階38 で入った）・`raise` / `rescue`・`is_a?`・既定引数（段階39 で入った）・継承・組み込みクラスを開いてメソッドを足す形（段階40 で入った）・`rescue` の `else`・`retry`・Struct（段階41 で入った）・Data・module の include（段階42 で入った）・module の関数 `def self.f`・`M::K`・`include Comparable`・組み込みの `<=>`（段階43 で入った）・`include Enumerable`（段階44 で入った）・残りの Enumerable（`sort_by`・`group_by`・`tally` など）・Array と Range の `each_with_object`・Integer の `step`（段階45 で入った。組み込みの Array・Range・Hash の Enumerable は段階46 で、Float の `step`・`zip`・`minmax`・`minmax_by`・ブロックの引数の入れ子の分解は段階47 で、配列を分解して受け取るブロック・`chunk_while`・`slice_when`・String の配列の `min`・`max`・`sort` は段階48 で、`print`・`format`・`sprintf`・`printf`・`String#%` は段階49 で入った） | 進行中 |
| L2 | ビット演算・バイナリの String・`bytes` / `pack`・変更できる String | その次 |
| L3 | 入出力・正規表現・スレッド・メタプログラミング | 意味論に入れない（入れないものは CLAUDE.md と拡張計画のとおり） |

「組み込みクラスを開いてメソッドを足す形」（`class Integer; def gcd(other) ... end; end`）は、今回の調査で L1 に足しました。
Spinel 自身が `builtins/*.rb` をこの形で書き、受け手を第1引数にした関数に書き換えて使っているので、Spinel の文法要素としても網羅の対象です。
L1 の中の順番は、これまでどおり段階ごとにユーザーが選びます。

## 実証（ラインを越えたら証明する性質）

題材は「Ruby で書く意味がある、または Ruby の側で完結している、Ruby の実行の土台になるコード」から選びました。
アプリケーションではなく、Spinel や CRuby が実際に Ruby で書いている組み込みとライブラリです。調査の詳細と表は
Claude Doc「証明する価値のある Ruby の土台（裏とり）」にあります。

難しさは、必要な機能が入ったあとに手で書く仕様の証明の量の見積もりです。物差しは `Specs/Gcd.lean`（106 行）、
`Specs/InsertionSort.lean`（319 行）、`Specs/Tally.lean`（419 行）。低は 150 行まで、中は 150〜400 行、高はそれ以上か新しい補題の層が要るもの。

### L0 で（いつでも始められる）

| 題材 | 出どころ | 証明したい性質 | 難しさ |
| --- | --- | --- | --- |
| `Integer#times` の裏づけ | CRuby 4.0.4 `numeric.rb`（`while` と `yield` で書かれた本物の定義） | 意味論が Lean で直接定めた `times` は、この Ruby の定義を評価した結果とどんなブロックでも一致する（break・next・例外・出力を含む）。系として「ブロックが受け手の変数を変えても回数は最初の値」 | 中（約 250 行）。**済み**（2026-12-02。`tests/programs/int_times.rb`・`Specs/IntTimes.lean`・`BlockRunLemmas.lean`、実際は約 500 行。docs/decisions/2026-12-02-int-times-demo.md） |
| `Integer#to_s(base)` と `String#to_i(base)` | Spinel では C（`lib/sp_cold.c`・`lib/sp_core.c`）。Ruby で書き直す | `to_s` の結果は base の数字だけで先頭に 0 がない。`to_i(to_s(n, b), b) = n` | 中（約 400 行）。**済み**（2026-12-02。`tests/programs/int_base.rb`・`Specs/IntBase.lean`、実際は約 800 行。docs/decisions/2026-12-02-int-base-demo.md） |
| 暦の計算 | Spinel `packages/date/date/core.rb`（ruby/date の pure Ruby 版、Feature #21264） | 通日 → 年月日 → 通日、有効な年月日 → 通日 → 年月日がもとに戻る（グレゴリオ暦の範囲） | 中〜高（約 400〜600 行。omega 1回では通らず、400 年・100 年・4 年・月の段ごとの補題が要る）。**済み**（2026-12-02。`tests/programs/date_jd.rb`・`Specs/DateJd.lean`、実際は約 500 行。docs/decisions/2026-12-02-date-jd-demo.md） |
| Enumerator の helper | Spinel `builtins/enumerator.rb` の 8 個 | `__enumw_map(a)` は `a.map` と同じ、など | 低（1個 50 行前後） |

### L1 の「組み込みクラスを開く形・`is_a?`・`raise`・既定引数・多重代入」を越えたら

| 題材 | 出どころ | 証明したい性質 | 難しさ |
| --- | --- | --- | --- |
| gcd・lcm・gcdlcm | Spinel `builtins/integer.rb`（Spinel での唯一の定義） | 任意の Integer で `Int.gcd`・`Int.lcm` と同じ | 低（約 200 行）。**一部済み**（2026-12-02 段階39。受け手を第1引数にした形で gcd・lcm と、Integer でない引数の TypeError。`tests/programs/int_gcd.rb`・`Specs/IntGcd.lean`、約 200 行。組み込みクラスを開く形はまだ）。**段階40 で、組み込みクラスを開く形のまま証明した**（`tests/programs/int_gcd_open.rb`・`Specs/IntGcdOpen.lean`。`x.gcd(y)`・`x.lcm(y)` と TypeError） |
| ceildiv | 同上 | b > 0 なら `b·(q−1) < a ≤ b·q` | 低（約 40 行） |
| digits | 同上 | 各桁は base 未満で `Σ dᵢ·baseⁱ = n`、0 は `[0]` | 低〜中（約 150 行） |
| 型の検査の枝 | 同上 | Integer でない引数で CRuby と同じ例外クラスとメッセージ | 低（約 50 行）。gcd は**済み**（`int_gcd_type_error`） |

### L1 の module の include を越えたら

| 題材 | 出どころ | 証明したい性質 | 難しさ |
| --- | --- | --- | --- |
| Enumerable | Spinel `builtins/enumerable.rb`（26 個のうち 6〜8 個、受け手は Array から） | tally は各要素の個数、partition は `(filter p, filter ¬p)`、min_by は最初の最小、any?・all?・find は List の関数、inject は foldl | 1個あたり低〜中。段階44 で、`each` の高階の仕様 `EachYields` から `sum`・`count`・`max` を出す一般の補題と、3つの点のスコアカードの例（`Specs/ScoreCard.lean`）は**済み**。段階45 で、途中で止まりうる `each` の仕様 `EachStops` から `find` の一般の補題 `enum_find_call` も**済み**。段階46 で `any?`・`first`・`include?` の一般の補題も**済み**。組み込みの Array（段階54）・Range と Hash（段階57）の `find`・`any?` の一般の仕様も**済み**。段階58 で `all?`・`none?`・`find_index`（include したクラスと組み込みの Array・Range・Hash）も**済み**。段階59 で値を渡す `find_index(obj)`（組み込みの Array）も**済み**。段階60 でブロックを覚える `chunk` の Enumerator の `each`（`ChunkYields`）も**済み**。段階61 で `chunk_while`・`slice_when` の Enumerator の `each` も**済み**。段階62 で区切りの中身の性質（区切りの中のとなりどうし・区切りの極大性）と、それを使う「狭義に増える連続した部分の最長」（`longest_ascending`）も**済み**。段階63 でブロックを覚える `chunk` の Enumerator の `map`（Enumerator の `map` の一般の仕様 `enumr_map_yieldsW`）と `chunk` の区切りの中身も**済み**。段階64 で Enumerator の `to_a`・`select`・`reject` の一般の仕様と `chunk` の場合も**済み**。段階65 で `chunk_while`・`slice_when` の Enumerator の `map`・`select`・`reject`・`to_a` と、Enumerator の `filter_map` の一般の仕様も**済み**。段階66 で Enumerator の `partition`（`chunk`・`chunk_while`・`slice_when`）と `take_while`（途中で止まる形 `PackStopsW`。配列・Range の Enumerator）の一般の仕様も**済み**。段階67 で `chunk_while`・`slice_when` の補題を、Proc が真偽値以外（`nil`・Integer など）を返す形に一般化したのも**済み**。段階68 で組み込みの Array の `take_while`・`drop_while` と Enumerator の `drop_while`（配列・Range・`chunk`・`slice_when`）の一般の仕様も**済み**。段階69 で `chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while` と、区切りの極大性（両どなりで切れていて、どちらにも伸ばせない）も**済み**。段階70 で `chunk` のキーに Symbol・nil・`:_separator`・`:_alone` を許す形（`each`・`to_a`・`select`・`reject`・`map`）も**済み**。段階71 で組み込みの Range・Hash の `take_while`・`drop_while` と Range の値を渡す `find_index(obj)` も**済み**。段階72 で `chunk` のキーが Symbol・nil・`:_separator`・`:_alone` の場合の `partition`・`drop_while`・`take_while` も**済み**。段階73 で `chunk` のキーが `_` で始まるほかの Symbol のときの RuntimeError（閉じた区切りを渡したあと例外で止まる。`each`・`map`）も**済み**。段階74 で Enumerator の `each_with_index` の一般の仕様、キーつき `chunk` の `each_with_index`・`filter_map`、予約された Symbol の例外の `to_a`・`select`・`filter_map`・`partition` も**済み**。段階75 で意味論に `Array#==`（別の番地の配列どうしを要素で比べる）を足し、Hash の値を渡す `find_index([k, v])` も**済み**。段階76 で予約された Symbol の例外の `reject`・`each_with_index`・`take_while`・`drop_while`、`chunk_while`・`slice_when` の `each_with_index`、意味論の `Hash#==`（組で比べる）も**済み**。段階77 で Array の `index`・`delete`・`uniq`（ブロックつきも）・`-` と、その一般の仕様（`uniq` は はじめて出た要素の列 `uniqL`）も**済み**。段階88 で状態を変えるブロックを渡す `uniq` の一般の仕様（不変条件つきの `arr_uniq_blk_inv`）も**済み** |
| Comparable | Spinel `builtins/comparable.rb` | lo ≤ hi なら `clamp` は `min(max(x, lo), hi)`、lo > hi なら ArgumentError。`between?` は `lo ≤ x ≤ hi` | Integer は低、Float は中。段階43 で、`<=>` が整数を返すクラスの一般の補題 `clamp_call`・`between_call` と、Integer の金額で比べる例（`Specs/MoneyClamp.lean`）は**済み** |

### L1 を越えたら

| 題材 | 出どころ | 証明したい性質 | 難しさ |
| --- | --- | --- | --- |
| Set | Spinel `packages/set/set.rb`（CRuby 4.0 では C のコアのクラスを、Spinel が配列で書き直したもの） | 要素が重複しない不変条件、`include?` は要素であること、和・積・差の所属の法則（Integer の要素から） | 中〜高（約 500 行） |

### L2 を越えたら

| 題材 | 出どころ | 証明したい性質 | 難しさ |
| --- | --- | --- | --- |
| bit_length | Spinel `builtins/integer.rb` | n > 0 なら `2^(r−1) ≤ n < 2^r` | 中（約 200 行） |
| IPAddr の核 | Spinel `packages/ipaddr`（CRuby の ipaddr 1.2.8） | `include?(x)` は `x & mask == net` と同値、など | 高（Int のビット演算の補題を自前で揃える） |

### 実証にしないもの

shellwords・uri・time などは本体が正規表現なので L3 で、意味論に入れない以上は実証の対象にしません。
`Float#round(n)` の Ruby 版は、意味論の `floatRoundN` と一致させるだけなら中〜高ですが、`Math.frexp` が要り、
「十進で最も近い値」という数学的な正しさは今の道具では見通しが立たないので、候補に留めます。

## 実証の進め方

- 機能を足す段階とは分けて、実証だけのスレッドで行う。ラインの完了条件には入れない
- 題材は実物から写して `tests/programs/` に置き、出典（ファイルとコミット）とライセンスを残す（Spinel は MIT、
  ruby/date・ipaddr は Ruby のライセンスか BSD-2-Clause、CRuby は Ruby のライセンスか BSD-2-Clause）。
  `bin/spinelean add` で定理の対象にし、仕様は `Specs/<Module>.lean` の「メソッドの仕様」より下に書く
- 写すときに書き換えた箇所（受け手を引数にする、`div` を `/` にするなど）はファイルの先頭に書く。書き換えは意味を変えないものに限る
- Spinel の C の実装を Ruby に置き換える提案（`to_s(base)`・`to_i(base)` など）は、`reports/` に下書きするだけで、提出は人が判断する
- 題材を写した結果が CRuby と Spinel で違えば、ふつうの差分テストの不一致と同じく分類して `reports/` に下書きする
