# はじめての spinelean の Ruby

spinelean の Ruby は、CRuby と Spinel の両方で動く Ruby のサブセット。spinelean の Ruby で書いた Ruby のファイルについて、
「このファイルを実行すると、こう出力する」という定理と、メソッドごとの仕様の定理を Lean で証明できる。
この文書は、ふつうに書いた Ruby を spinelean の Ruby に通すまでの手引き（段階33）。仕様の証明の書き方は
[spinelean-spec-guide.md](spinelean-spec-guide.md)、何が証明済みで何を信頼しているかは [trust-boundary.md](trust-boundary.md)。

## 1. 流れ

```sh
cd lean && lake build && cd ..                 # 最初に1回
bin/spinelean check my.rb                          # spinelean で読めるか・意味論で挙動が定まるか
bin/spinelean run   my.rb                          # CRuby・Spinel・意味論で実行して比べる
bin/spinelean add   my.rb MyProg                   # 定理の対象にして、全体の出力の定理を証明する
bin/spinelean add   my.rb MyProg --by-spec         # 計算が重いとき。主張とひな形だけを作り、仕様の証明を手で書く
```

`check` は、spinelean の Ruby の外のところを**まとめて**、行と説明と書き換えの案つきで出す（段階33）。

```
$ bin/spinelean check tests/spinelean/many_problems.rb
spinelean: tests/spinelean/many_problems.rb は spinelean の Ruby の外です（6 か所）
  4 行目: `A::B` の形の定数（`Float::INFINITY` など）はまだありません
       4 | LIMIT = Float::INFINITY
         → トップレベルに `LIMIT = 10` のように代入した定数を使ってください
  ...
  27 行目: ブロックつきの `each_with_object` は spinelean の Ruby にありません
      27 | [1, 2].each_with_object([]) { |x, acc| print x }
         → `each` と外のローカル変数で書けます
```

1つの文の中に読めないところが2つあれば、先に見つかった1つだけを出す。直して `check` をもう一度流す。

## 2. 書けるもの（おおまかに）

細かい対応は「Ruby の文法と Lean での意味」の対応表（Artifact）と `docs/decisions/` を見る。

- **値**: Integer（CRuby は多倍長、Spinel は int64）、Float、String（ASCII）、Symbol（`:name` の形。段階38）、`true` / `false` / `nil`、Array、Hash（キーは Integer・String・Symbol・nil・true・false・Float。nil・true・false は段階78、Float は段階79 で NaN と -0.0 を除く）、Range（`a..b`・`a...b`）
- **式と文**: ローカル変数、トップレベルの定数（`LIMIT = 10` を1回だけ代入し、メソッドの中からも読める。段階38）、
  多重代入（`a, b = b, a + b`・`a, b = xs`。左辺はローカル変数・インスタンス変数・クラス変数で、値を使わない位置だけ。段階38）、
  複合代入（`+=` など、`||=`）、`if` / `unless` / `elsif` / 三項演算子 / 修飾子の `if`・`unless`、`case/when`（値と範囲）、
  `while` / `until` / `begin ... end while`、`&&` / `||` / `!`、式展開 `"#{x}"`
- **メソッド**: トップレベルの `def`（必須の引数、後ろに既定値つきの引数 `def f(a, b = a + 1)`（段階39）と `&blk`）、再帰、`return`、`yield` / `block_given?`
  - トップレベルの `def` の名前には、どのオブジェクトもすでに持っている名前（`puts`・`print`・`format`・`to_s`・`hash`・`select` など）と、
    Ruby が値に暗黙に問い合わせる名前（`to_ary`・`to_str`・`each`・`size`・`call` など）を使えない（2026-12-04。トップレベルの `def` は
    Object のメソッドになるので、同じ名前の組み込みの挙動と入れ替わる）。`check` が別の名前（`my_size` など）を案内する
  - クラス・モジュール・Struct の本体からトップレベルのメソッドや組み込みの `format`・`loop` などをレシーバなしで呼ぶ形は、
    self のクラスが同じ名前のメソッドを持ちうるとき（Struct の本体の `sum`、モジュールの関数の中の `name` など）は読めない。
    `check` がどちらの名前を変えればよいかを案内する（docs/decisions/2026-12-04-receiverless-calls.md）
- **例外**（段階39）: `raise "m"`・`raise C`・`raise C, m`・`raise C.new(m)`・`raise e`（C は組み込みの例外クラス）、
  `begin ... rescue C1, C2 => e ... rescue => e ... ensure ... end`、メソッドとブロックの本体に書く `rescue`・`ensure`、`x rescue y`、
  `e.message`。クラスの判定 `x.is_a?(C)`・`x.kind_of?(C)`（組み込みのクラス・モジュールと、ファイルで定義したクラス）
- **クラス**: `class C`、`initialize`、インスタンス変数、`attr_reader` / `attr_writer` / `attr_accessor`。段階40 から、継承 `class C < P`（P はファイルで前に定義したクラスか例外クラス）・`super`・自前の例外クラス（`class MyError < StandardError; end`）と、Integer・Float・String を開いてメソッドを足す形（`class Integer; def gcd(other) ... end; end`。意味論の組み込みのメソッドの名前は足せない）
- **ブロック**: `each`・`map`・`times`・`each_pair`・`select`・`filter`・`reject`・`sum`・`count`・`inject`・`reduce`・`each_with_index`、
  Integer の `upto`・`downto`、String の `each_char`、Array の `each_slice`（段階35）、
  `next` / `break`、`proc` / `lambda` / `Proc.new` と `call`、`&` で Proc を渡す
- **組み込みメソッド（レシーバつき）**: クラスによって使えるものが違う。使えない組み合わせは `check` が「意味論の対象外」と知らせ、
  書き換えの案があれば出す
  - Array: `length`・`size`・`[]`・`[]=`・`push`・`<<`・`pop`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`・`sum`・`count`・`min`・`max`・`sort`・`to_s`・`inspect`、`shift`（段階78）・`unshift`・`prepend`・`insert`（段階79）
  - Hash: `[]`・`[]=`・`fetch`・`key?`・`has_key?`・`include?`・`member?`・`delete`・`keys`・`values`・`empty?`・`length`・`size`・`count`・`to_s`・`inspect`
  - String: `length`・`[]`・`to_i`・`to_s`・`inspect`・`reverse`・`upcase`・`downcase`・`split`（引数なしか区切りの String 1つ）・`chars`・`empty?`・`include?`・`ord`、
    `+`・`*`・`==`・`!=`（大小の比較・`<<` はまだない）
  - Integer・Float: 四則と比較、`to_s`・`to_f`・`to_i`・`floor`・`ceil`・`round`・`truncate`（Float は桁数つきも）、
    Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`（印字できる ASCII と `\n` などの名前のある制御文字）
  - Symbol: `==`・`!=`・`to_s`・`to_sym`・`inspect`・`length`・`size`（String の `to_sym` も）、`case/when` の `when :a`
  - Range: `include?`・`member?`・`cover?`・`===`・`first`・`last`・`sum`・`count`・`min`・`max`
- **出力**: `puts`・`p`・`print`・`printf`（段階49）。書式は `format`・`sprintf`・`"%05.2f" % x`・`"%d-%d" % [a, b]`（`%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%` と、フラグ `-`・`0`・`+`・空白、幅、精度）

## 3. ふつうの Ruby からの書き換え

`check` が出す案と同じもの。どれも `tests/spinelean/rewrites.rb` で CRuby・Spinel・意味論の一致を `make check` が確かめている。

| ふつうの Ruby | spinelean の Ruby での書き方 |
|---|---|
| `s << t`（String） | `s = s + t` |
| `x.nil?` | `x == nil` |
| `1.step(9, 3) { ... }` | `while`（`i += 3`） |
| `(1..10).each_slice(3) { ... }` | 配列に集めてから `xs.each_slice(3) { ... }` |
| `xs.each_with_object([]) { ... }` | `each` と外のローカル変数 |
| `Float::INFINITY` などの `A::B` | トップレベルに代入した定数（`LIMIT = 10`） |
| `x = (a, b = b, a)`（多重代入の値を使う） | 多重代入を1つの文にして、次の文で使う |
| `first, *rest = xs` | `xs[0]` のような添字で1つずつ取り出す |
| `xs[i], xs[j] = xs[j], xs[i]` | `t = xs[i]`、`xs[i] = xs[j]`、`xs[j] = t` |
| `:"key#{k}"` | `"key#{k}".to_sym` |
| `raise`（引数なしの投げ直し） | `rescue => e` で受けて `raise e`（段階39） |
| `raise MyError`（自分で定義した例外クラス） | 組み込みの例外クラスとメッセージ（`raise ArgumentError, "invalid input"`。段階39） |
| クラスの `def to_s` | 別の名前（`describe` など）。`to_s`・`inspect`・`hash` などは Ruby が暗黙に呼ぶので定義できない |

## 4. まだ書けないもの

段階33 に、ふつうに書いた Ruby のプログラム 17 本（`tests/spinelean_survey/`）を `check` に通した。そのまま通ったのは 0 本で、
3 節の書き換えで通るようになったのが 11 本（`tests/spinelean_survey/rewritten/`。CRuby・Spinel・意味論で一致）、
機能を足さないと書けないものが 6 本だった（`$CRUBY harness/spinelean_survey.rb [DIR]` で流し直せる）。

段階34 でよく使う組み込みメソッド（Array の `<<`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`、Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`、
String の `split`・`upcase`・`downcase`・`reverse`・`chars`・`ord`・`include?`・`empty?`・`*`）を足し、
そのまま通るのが 4 本（`reverse_str.rb`・`wordcount.rb` が新しく通る）、書き換えを含めて通るのが 14 本になった
（`caesar.rb` は `each_char` を `chars.each` に書き換えて通る）。機能を足さないと書けないのは 3 本（`each_slice`・`format`・`Struct`）。

段階35 でブロックつきの `upto`・`downto`・`each_char`・`each_slice`（配列）を足し、`each_slice.rb` も書き換えで通るようになった
（Range の `each_slice` と `each_with_object` はまだないので、配列に集めてから分け、外の変数に集める）。書き換えを含めて通るのは 15 本、
機能を足さないと書けないのは 2 本（`format`・`Struct`）。

段階41 で `Struct` を足し、`struct_point.rb` がそのまま通るようになった。機能を足さないと書けないのは 1 本（`format`）。
段階49 で `format`・`String#%` を足し、`format.rb` は `255.to_s(2)`（基数つきの `to_s`）の行だけが残った。

段階38 で Symbol・定数・多重代入を足し、そのまま通るのが 7 本になった（`symbols.rb`・`multi_assign.rb`・`matrix.rb` が新しく通る）。

段階39 で既定引数・`is_a?`・`raise`・`rescue`・`ensure` を足し、そのまま通るのが 8 本になった（`rescue_div.rb` が新しく通る）。
`rescue => @x` のように例外をインスタンス変数で受ける形は、Spinel のバグ（`reports/2026-12-02-rescue-ivar-reference.md`）で
Spinel では nil のままなので、ローカル変数で受けるとよい。

段階78 で `Array#shift` を足し、そのまま通るのが 13 本になった（`queue_sim.rb` は `shift` と `until` だけが残っていて、ここで通るようになった）。

書き換えでは済まないもの、済むがよく使うもの:

- 段階38 で Symbol・定数・多重代入が入った。まだないのは、`A::B` の形の定数・定数の再代入・`*` を使う多重代入・
  左辺が変数でない多重代入（`xs[i]`・`obj.x`・入れ子）・多重代入の値を使う形・識別子でない Symbol（`:"a b"`・`:+`）・Symbol の大小の比較
- 段階41 で `Struct` が入った（`P = Struct.new(:x, :y)`・`do ... end` の中の `def`・`class P < Struct.new(...)`・`==`・`to_a`・表示）。
  段階42 で Struct の `to_h`・`members`・`each`（ブロックつき）と、`Data`（`P = Data.define(:x, :y)`・`P.new(1, 2)`・メンバーの順の
  `P.new(x: 1, y: 2)`・`==`・`to_h`・`with(y: 3)`・表示）、`module M`（インスタンスメソッドの `def` だけ）とクラス・Struct・Data の本体の
  `include M`・`is_a?(M)` が入った。段階43 で module の関数（`def self.f` と `M.f(...)`）・module の本体の定数と `M::K`・`include Comparable`
  （`def <=>` を書くと `<`・`<=`・`>`・`>=`・`==`・`between?`・`clamp(lo, hi)` が使える）・組み込みの `<=>` が入った。
  段階44 で `include Enumerable` が入った（引数のない `def each` を書くと、`to_a`・`map`・`select`・`reject`・`filter_map`・`partition`・
  `take_while`・`drop_while`（段階68）・`find`・`find_index`・`include?`・`count`・`sum`・`min`・`max`・`sort`・`inject`・`each_with_index`・`each_with_object`・
  `first`・`take`・`any?`・`all?`・`none?` などが使える。`each` は `yield` に値を1つだけ渡す。2つ渡したいときは `yield [a, b]`）。
  まだないのは、`keyword_init:`、Struct・Data の継承、メンバーの順でない `P.new(y: 2, x: 1)`、
  Comparable・Enumerable を include したクラスの継承・Struct や Data への include・`clamp(range)`、Enumerable の `min(n)` など、
  Float を足す `sum`、自前のクラスの開き直し
- 段階45 で Enumerable の `min_by`・`max_by`・`sort_by`・`group_by`・`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・
  `reverse_each` と、Array・Range の `each_with_object(memo) { |x, memo| ... }`、Integer の `(a..b).step(s) { ... }`・`a.step(b, s) { ... }` が入った。
  `sort_by` は、キーがどれも違う Integer か、どれも違う String のときだけ（同じキーがあると CRuby の並びが決まらない）。
  `group_by`・`tally`・`uniq` のキーは Hash と同じく Integer・String・Symbol。`size` を定義したクラスの `each_slice`・`each_cons` はまだない。
  Float の `step` は段階47 で入った
- 段階46 で、組み込みの Array・Range・Hash でも Enumerable のメソッド（`sort_by`・`min_by`・`max_by`・`group_by`・`tally`・`uniq`・`partition`・
  `filter_map`・`flat_map`・`each_cons`・`find`・`find_index`・`any?`・`all?`・`none?` など）が使える（Enumerable の本体が `each` を呼んで動く）。
  Hash では、ブロックに組の配列 `[k, v]` が1つ渡る（`|k, v|` で分けて受け取れる）。Hash の `each_with_index`・`each_with_object`・`inject` も使える
  （段階47 から `h.each_with_object(memo) { |(k, v), memo| ... }` と書ける）。Array の `reverse_each`・`to_h`、
  Hash の `to_h`・`min`・`max`・`sort` はまだない（Array の `take_while` と、`drop_while` は段階68 で、ブロックつきの Array の `uniq` は段階77 で入った）
- 段階47 で Float の `step`（`1.0.step(2.0, 0.5) { |x| ... }`・`(1..2).step(0.5) { ... }`。CRuby と同じく回数を先に計算し、
  `i` 回目の値は足し込まずに `i * 幅 + 始まり` で作る）、`zip`（引数は 0〜3 個の配列）、`minmax`、`minmax_by` と、ブロックの引数の入れ子の分解
  `|(k, v), memo|`・`|(a, b)|` が入った。入れ子の中の入れ子 `|(a, (b, c))|` と `*` はまだない
- 段階48 で、組み込みの `each`・`map` などに `|a, b|` のように引数が2つ以上のブロックを渡して配列を分ける形（`[[1, 2]].map { |a, b| a + b }`。
  足りない引数は nil、多い要素は捨てる）、`chunk_while`・`slice_when`（`xs.chunk_while { |a, b| b == a + 1 }.to_a` のように、すぐに `.to_a` を
  つけた形だけ。ブロックの中の `break` はまだない）、要素がどれも String の配列の `min`・`max`・`minmax`・`sort`（辞書順）が入った。
  Integer と String がまざった配列の `min` などと、Hash の `each { |pair| ... }`（引数1つのブロックに組を渡す形）はまだない
- 段階50 で Enumerator が入った。ブロックが要る組み込みのメソッドをブロックなしで呼ぶと Enumerator になり、`xs.each_with_index.map { |x, i| ... }`・
  `xs.map.with_index(1) { |x, i| ... }`・`xs.each_slice(2).to_a`・`4.times.map { |i| ... }`・`"abc".each_char.with_index { ... }` のように
  `map`・`to_a`・`with_index` などにつなげられる。`chunk`（`xs.chunk { |x| ... }.to_a`。`chunk_while` と同じく `.to_a` をつけた形だけ）と、
  Integer と Float の混ざった配列の `min`・`max`・`sort` も入った。まだないのは、`size`、
  `Enumerator.new { |y| ... }`、`p` で Enumerator を出す形、`map` などの Enumerator にそのまま `each { ... }`・`each_with_index { ... }` を
  つなぐ形（`map.with_index { ... }` と書ける）、`chunk { ... }.each { ... }`（`.to_a.each { ... }` と書ける）。`step` の Enumerator は段階81 で入った
- 段階81 でブロックなしの `step` が入った。`1.step(9, 2).to_a`・`(1..10).step(3).map { ... }`・`(1..10) % 3`・`1.step(20, 4).size`・`.last(2)` のように
  Enumerator::ArithmeticSequence を作って使える（`begin`・`end`・`step`・`exclude_end?`・`==` も CRuby と同じ。Spinel は配列にするので、
  この5つと `next`・Float の列の `first` は Spinel と違う。`reports/2026-12-04-arith-seq-array.md`）。まだないのは、終わりのない `1.step`、
  `step(by: 2, to: 9)`、Float が絡む `last`
- 段階51 で外部イテレータの `next`・`peek`・`rewind` と、ブロックつきの `loop do ... end` が入った。`loop` は StopIteration で止まるので、
  `a = xs.each` から `loop do ... a.next ... end` で1つずつ取り出せる（例: `tests/programs/enumerator_next.rb` の2つの並びのマージ）。
  まだないのは、Hash の Enumerator と配列の `each_slice`・`each_cons` の Enumerator の `next`、`x = loop do ... end` のように値を使う `loop` が
  StopIteration で終わる形（値は StopIteration#result。`break v` で返す形は書ける）、`e.result`、ブロックなしの `loop`
- 段階39 で例外が入った。まだないのは、引数なしの `raise`（`rescue` の `else` と `retry` は段階41 で入った）・
  `e.class`・`e.inspect`・`p e`・`e.backtrace`、Spinel モードで整数のあふれ（RangeError）を `rescue` する形（意味論の対象外）
- 段階49 で `format`・`sprintf`・`printf`・`String#%`・`print` が入った。まだないのは、`%e`・`%g`・`%c`・`%p`・`#` フラグ・`*` の幅・`%<name>d`・`%{name}`・`1$`、
  負の数を符号のフラグなしで `%x`・`%o`・`%b` に出す形（CRuby は `..f01` のように出す）、`%d` に文字列を渡す形、`%f` の無限大・NaN、
  左辺が文字列のリテラルでない `s % [a, b]`（配列を渡す形。値を1つ渡す `s % x` は読む）、引数なしの `print`、`Integer#to_s(base)`
- Array の `compact` など（`index`・`delete`・`uniq`・`-` は段階77、`shift` は段階78、`unshift`・`prepend`・`insert` は段階79、`rotate`・`rotate!` は段階80 で入った）、
  NaN と -0.0 を Hash のキー・`uniq`・`-` の要素にする形（段階79）、String の `<<`（書き換え）・大小の比較・正規表現

ファイルの中で定義していないメソッドをレシーバなしで呼ぶ形（`rand`・`gets`・定義していない `foo`）は読まない（段階33。`format`・`print` などは段階49 から読む）。
意味論ではこれを NoMethodError にしていたが、CRuby では Kernel のメソッドが動いたり NameError になったりして食い違うため。
