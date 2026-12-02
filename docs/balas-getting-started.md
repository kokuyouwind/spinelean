# はじめての BalasRuby

BalasRuby は、CRuby と Spinel の両方で動く Ruby のサブセット。BalasRuby で書いた Ruby のファイルについて、
「このファイルを実行すると、こう出力する」という定理と、メソッドごとの仕様の定理を Lean で証明できる。
この文書は、ふつうに書いた Ruby を BalasRuby に通すまでの手引き（段階33）。仕様の証明の書き方は
[balas-spec-guide.md](balas-spec-guide.md)、何が証明済みで何を信頼しているかは [trust-boundary.md](trust-boundary.md)。

## 1. 流れ

```sh
cd lean && lake build && cd ..                 # 最初に1回
bin/balas check my.rb                          # BalasRuby として読めるか・意味論で挙動が定まるか
bin/balas run   my.rb                          # CRuby・Spinel・意味論で実行して比べる
bin/balas add   my.rb MyProg                   # 定理の対象にして、全体の出力の定理を証明する
bin/balas add   my.rb MyProg --by-spec         # 計算が重いとき。主張とひな形だけを作り、仕様の証明を手で書く
```

`check` は、BalasRuby の外のところを**まとめて**、行と説明と書き換えの案つきで出す（段階33）。

```
$ bin/balas check tests/balas/many_problems.rb
balas: tests/balas/many_problems.rb は BalasRuby の外です（6 か所）
  4 行目: `A::B` の形の定数（`Float::INFINITY` など）はまだありません
       4 | LIMIT = Float::INFINITY
         → トップレベルに `LIMIT = 10` のように代入した定数を使ってください
  ...
  27 行目: ブロックつきの `each_with_object` は BalasRuby にありません
      27 | [1, 2].each_with_object([]) { |x, acc| print x }
         → `each` と外のローカル変数で書けます
```

1つの文の中に読めないところが2つあれば、先に見つかった1つだけを出す。直して `check` をもう一度流す。

## 2. 書けるもの（おおまかに）

細かい対応は「Ruby の文法と Lean での意味」の対応表（Artifact）と `docs/decisions/` を見る。

- **値**: Integer（CRuby は多倍長、Spinel は int64）、Float、String（ASCII）、Symbol（`:name` の形。段階38）、`true` / `false` / `nil`、Array、Hash（キーは Integer・String・Symbol）、Range（`a..b`・`a...b`）
- **式と文**: ローカル変数、トップレベルの定数（`LIMIT = 10` を1回だけ代入し、メソッドの中からも読める。段階38）、
  多重代入（`a, b = b, a + b`・`a, b = xs`。左辺はローカル変数・インスタンス変数・クラス変数で、値を使わない位置だけ。段階38）、
  複合代入（`+=` など、`||=`）、`if` / `unless` / `elsif` / 三項演算子 / 修飾子の `if`・`unless`、`case/when`（値と範囲）、
  `while` / `until` / `begin ... end while`、`&&` / `||` / `!`、式展開 `"#{x}"`
- **メソッド**: トップレベルの `def`（必須の引数と `&blk`）、再帰、`return`、`yield` / `block_given?`
- **クラス**: `class C`（継承なし）、`initialize`、インスタンス変数、`attr_reader` / `attr_writer` / `attr_accessor`
- **ブロック**: `each`・`map`・`times`・`each_pair`・`select`・`filter`・`reject`・`sum`・`count`・`inject`・`reduce`・`each_with_index`、
  Integer の `upto`・`downto`、String の `each_char`、Array の `each_slice`（段階35）、
  `next` / `break`、`proc` / `lambda` / `Proc.new` と `call`、`&` で Proc を渡す
- **組み込みメソッド（レシーバつき）**: クラスによって使えるものが違う。使えない組み合わせは `check` が「意味論の対象外」と知らせ、
  書き換えの案があれば出す
  - Array: `length`・`size`・`[]`・`[]=`・`push`・`<<`・`pop`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`・`sum`・`count`・`min`・`max`・`sort`・`to_s`・`inspect`
  - Hash: `[]`・`[]=`・`fetch`・`key?`・`has_key?`・`include?`・`member?`・`delete`・`keys`・`values`・`empty?`・`length`・`size`・`count`・`to_s`・`inspect`
  - String: `length`・`[]`・`to_i`・`to_s`・`inspect`・`reverse`・`upcase`・`downcase`・`split`（引数なしか区切りの String 1つ）・`chars`・`empty?`・`include?`・`ord`、
    `+`・`*`・`==`・`!=`（大小の比較・`<<` はまだない）
  - Integer・Float: 四則と比較、`to_s`・`to_f`・`to_i`・`floor`・`ceil`・`round`・`truncate`（Float は桁数つきも）、
    Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`（印字できる ASCII と `\n` などの名前のある制御文字）
  - Symbol: `==`・`!=`・`to_s`・`to_sym`・`inspect`・`length`・`size`（String の `to_sym` も）、`case/when` の `when :a`
  - Range: `include?`・`member?`・`cover?`・`===`・`first`・`last`・`sum`・`count`・`min`・`max`
- **出力**: `puts` と `p`

## 3. ふつうの Ruby からの書き換え

`check` が出す案と同じもの。どれも `tests/balas/rewrites.rb` で CRuby・Spinel・意味論の一致を `make check` が確かめている。

| ふつうの Ruby | BalasRuby での書き方 |
|---|---|
| `s << t`（String） | `s = s + t` |
| `x.nil?` | `x == nil` |
| `1.step(9, 3) { ... }` | `while`（`i += 3`） |
| `(1..10).each_slice(3) { ... }` | 配列に集めてから `xs.each_slice(3) { ... }` |
| `xs.each_with_object([]) { ... }` | `each` と外のローカル変数 |
| `xs.uniq` | Hash のキーに入れて `keys` |
| `xs.index(v)` | `each_with_index` で探す |
| `format("%d", x)` | `"#{x}"` |
| `loop do ... end` | `while true` と `break` |
| `Float::INFINITY` などの `A::B` | トップレベルに代入した定数（`LIMIT = 10`） |
| `x = (a, b = b, a)`（多重代入の値を使う） | 多重代入を1つの文にして、次の文で使う |
| `first, *rest = xs` | `xs[0]` のような添字で1つずつ取り出す |
| `xs[i], xs[j] = xs[j], xs[i]` | `t = xs[i]`、`xs[i] = xs[j]`、`xs[j] = t` |
| `:"key#{k}"` | `"key#{k}".to_sym` |
| `rescue ZeroDivisionError` | 先に `if b == 0` で調べる |
| クラスの `def to_s` | 別の名前（`describe` など）。`to_s`・`inspect`・`hash` などは Ruby が暗黙に呼ぶので定義できない |

## 4. まだ書けないもの

段階33 に、ふつうに書いた Ruby のプログラム 17 本（`tests/balas_survey/`）を `check` に通した。そのまま通ったのは 0 本で、
3 節の書き換えで通るようになったのが 11 本（`tests/balas_survey/rewritten/`。CRuby・Spinel・意味論で一致）、
機能を足さないと書けないものが 6 本だった（`$CRUBY harness/balas_survey.rb [DIR]` で流し直せる）。

段階34 でよく使う組み込みメソッド（Array の `<<`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`、Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`、
String の `split`・`upcase`・`downcase`・`reverse`・`chars`・`ord`・`include?`・`empty?`・`*`）を足し、
そのまま通るのが 4 本（`reverse_str.rb`・`wordcount.rb` が新しく通る）、書き換えを含めて通るのが 14 本になった
（`caesar.rb` は `each_char` を `chars.each` に書き換えて通る）。機能を足さないと書けないのは 3 本（`each_slice`・`format`・`Struct`）。

段階35 でブロックつきの `upto`・`downto`・`each_char`・`each_slice`（配列）を足し、`each_slice.rb` も書き換えで通るようになった
（Range の `each_slice` と `each_with_object` はまだないので、配列に集めてから分け、外の変数に集める）。書き換えを含めて通るのは 15 本、
機能を足さないと書けないのは 2 本（`format`・`Struct`）。

段階38 で Symbol・定数・多重代入を足し、そのまま通るのが 7 本になった（`symbols.rb`・`multi_assign.rb`・`matrix.rb` が新しく通る）。

書き換えでは済まないもの、済むがよく使うもの:

- 段階38 で Symbol・定数・多重代入が入った。まだないのは、`A::B` の形の定数・定数の再代入・`*` を使う多重代入・
  左辺が変数でない多重代入（`xs[i]`・`obj.x`・入れ子）・多重代入の値を使う形・識別子でない Symbol（`:"a b"`・`:+`）・Symbol の大小の比較
- クラスの継承、`Struct`
- 例外（`raise`・`rescue`）
- `format`・`print`、`step` / `each_with_object`・Range の `each_slice` などのブロックつきのメソッド
- Array の `shift`・`unshift`・`uniq`・`index`、String の `<<`（書き換え）・大小の比較・正規表現

ファイルの中で定義していないメソッドをレシーバなしで呼ぶ形（`format(...)`・`rand`・定義していない `foo`）は読まない（段階33）。
意味論ではこれを NoMethodError にしていたが、CRuby では Kernel のメソッドが動いたり NameError になったりして食い違うため。
