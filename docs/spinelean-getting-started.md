# はじめての spinelean の Ruby

spinelean の Ruby は、CRuby と Spinel の両方で動く Ruby のサブセット。このサブセットで書いた Ruby ファイルについて、「このファイルを実行すると、こう出力する」という定理と、メソッドごとの仕様を示す定理を Lean で証明できる。
この文書は、通常の Ruby コードを spinelean の Ruby に通すまでの手引き（段階33）。仕様証明の書き方は [spinelean-spec-guide.md](spinelean-spec-guide.md)、何が証明済みで何を信頼しているかは [trust-boundary.md](trust-boundary.md)。

## 1. 流れ

```sh
cd lean && lake build && cd ..                 # 最初に1回
bin/spinelean check my.rb                          # spinelean で読めるか・意味論で挙動が定まるか
bin/spinelean run   my.rb                          # CRuby・Spinel・意味論で実行して比べる
bin/spinelean add   my.rb MyProg                   # 定理の対象にして、全体の出力の定理を証明する
bin/spinelean add   my.rb MyProg --by-spec         # 計算が重いとき。主張とひな形だけを作り、仕様の証明を手で書く
```

`check` は、spinelean の Ruby に収まらない箇所を**まとめて**検出し、行番号・説明・書き換え案つきで表示する（段階33）。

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

1つの文の中に読めない箇所が2つあれば、先に見つかった1つだけを表示する。修正してから `check` をもう一度実行する。

## 2. 書けるもの（おおまかに）

細かい対応は「Ruby の文法と Lean での意味」の対応表（Artifact）と `docs/decisions/` を参照する。

- 値: Integer（CRuby は多倍長、Spinel は int64）、Float、String（ASCII）、Symbol（`:name` 形式。段階38）、`true` / `false` / `nil`、Array、Hash（キーは Integer・String・Symbol・nil・true・false・Float。nil・true・false は段階78、Float は段階79 で NaN と -0.0 を除く）、Range（`a..b`・`a...b`）
- 式と文: ローカル変数、トップレベル定数（`LIMIT = 10` のように1回だけ代入し、メソッド内からも読める。段階38）、多重代入（`a, b = b, a + b`・`a, b = xs`。左辺はローカル変数・インスタンス変数・クラス変数で、式の結果を使わない位置に限る。段階38）、複合代入（`+=` など、`||=`）、`if` / `unless` / `elsif` / 三項演算子 / 後置の `if`・`unless`、`case/when`（値と範囲）、`while` / `until` / `begin ... end while`、`&&` / `||` / `!`、式展開 `"#{x}"`
- メソッド: トップレベルの `def`（必須引数、後ろにデフォルト値付き引数 `def f(a, b = a + 1)`（段階39）と `&blk`）、再帰、`return`、`yield` / `block_given?`
  - トップレベルの `def` には、全オブジェクトがすでに持つメソッド名（`puts`・`print`・`format`・`to_s`・`hash`・`select` など）と、Ruby が値に対して暗黙に問い合わせる名前（`to_ary`・`to_str`・`each`・`size`・`call` など）を使えない（2026-12-04。トップレベルの `def` は Object のメソッドになり、同名の組み込み挙動を上書きしてしまうため）。該当すると `check` が別の名前（`my_size` など）を案内する
  - クラス・モジュール・Struct の本体からトップレベルメソッドや組み込みの `format`・`loop` などをレシーバなしで呼ぶ場合、self のクラスが同名のメソッドを持ちうるとき（Struct 本体内の `sum`、モジュール関数内の `name` など）は読み込めない。`check` がどちらの名前を変えるべきかを案内する（docs/decisions/2026-12-04-receiverless-calls.md）
- 例外（段階39）: `raise "m"`・`raise C`・`raise C, m`・`raise C.new(m)`・`raise e`（C は組み込み例外クラス）、`begin ... rescue C1, C2 => e ... rescue => e ... ensure ... end`、メソッドやブロックの本体に書く `rescue`・`ensure`、`x rescue y`、`e.message`。クラス判定 `x.is_a?(C)`・`x.kind_of?(C)`（組み込みのクラス・モジュールと、ファイル内で定義したクラス）
- クラス: `class C`、`initialize`、インスタンス変数、`attr_reader` / `attr_writer` / `attr_accessor`。段階40 から継承 `class C < P`（P はファイル内で前に定義したクラスまたは例外クラス）・`super`・独自例外クラス（`class MyError < StandardError; end`）と、Integer・Float・String を開いてメソッドを追加する構文（`class Integer; def gcd(other) ... end; end`。意味論の組み込みメソッドと同じ名前は追加できない）に対応した
- ブロック: `each`・`map`・`times`・`each_pair`・`select`・`filter`・`reject`・`sum`・`count`・`inject`・`reduce`・`each_with_index`、Integer の `upto`・`downto`、String の `each_char`、Array の `each_slice`（段階35）、`next` / `break`、`proc` / `lambda` / `Proc.new` と `call`、`&` で Proc を渡す呼び出し
- 組み込みメソッド（レシーバ付き）: クラスによって使えるメソッドが異なる。未対応の組み合わせは `check` が「意味論の対象外」と通知し、書き換え案があれば表示する
  - Array: `length`・`size`・`[]`・`[]=`・`push`・`<<`・`pop`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`・`sum`・`count`・`min`・`max`・`sort`・`to_s`・`inspect`、`shift`（段階78）・`unshift`・`prepend`・`insert`（段階79）
  - Hash: `[]`・`[]=`・`fetch`・`key?`・`has_key?`・`include?`・`member?`・`delete`・`keys`・`values`・`empty?`・`length`・`size`・`count`・`to_s`・`inspect`
  - String: `length`・`[]`・`to_i`・`to_s`・`inspect`・`reverse`・`upcase`・`downcase`・`split`（引数なしか区切り文字の String 1つ）・`chars`・`empty?`・`include?`・`ord`、`+`・`*`・`==`・`!=`（大小比較と `<<` は未対応）
  - Integer・Float: 四則演算と比較、`to_s`・`to_f`・`to_i`・`floor`・`ceil`・`round`・`truncate`（Float は桁数指定も可能）、Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`（印字可能な ASCII と `\n` など名前付きの制御文字）
  - Symbol: `==`・`!=`・`to_s`・`to_sym`・`inspect`・`length`・`size`（String の `to_sym` も含む）、`case/when` の `when :a`
  - Range: `include?`・`member?`・`cover?`・`===`・`first`・`last`・`sum`・`count`・`min`・`max`
- 出力: `puts`・`p`・`print`・`printf`（段階49）。書式指定は `format`・`sprintf`・`"%05.2f" % x`・`"%d-%d" % [a, b]`（`%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%` と、フラグ `-`・`0`・`+`・空白、幅、精度）

## 3. ふつうの Ruby からの書き換え

`check` が出す書き換え案と同じもの。いずれも `tests/spinelean/rewrites.rb` を使い、CRuby・Spinel・意味論が一致することを `make check` で確かめている。

| 通常の Ruby | spinelean の Ruby での書き方 |
|---|---|
| `s << t`（String） | `s = s + t` |
| `x.nil?` | `x == nil` |
| `1.step(9, 3) { ... }` | `while`（`i += 3`） |
| `(1..10).each_slice(3) { ... }` | 配列に集めてから `xs.each_slice(3) { ... }` |
| `xs.each_with_object([]) { ... }` | `each` と外側のローカル変数 |
| `Float::INFINITY` などの `A::B` | トップレベルに代入した定数（`LIMIT = 10`） |
| `x = (a, b = b, a)`（多重代入の値を使う） | 多重代入を1つの文にし、次の文で使う |
| `first, *rest = xs` | `xs[0]` のような添字で1つずつ取り出す |
| `xs[i], xs[j] = xs[j], xs[i]` | `t = xs[i]`、`xs[i] = xs[j]`、`xs[j] = t` |
| `:"key#{k}"` | `"key#{k}".to_sym` |
| `raise`（引数なしの再送出） | `rescue => e` で受けて `raise e`（段階39） |
| `raise MyError`（自前の例外クラス） | 組み込み例外クラスとメッセージ（`raise ArgumentError, "invalid input"`。段階39） |
| クラスの `def to_s` | 別の名前（`describe` など）。`to_s`・`inspect`・`hash` などは Ruby が暗黙に呼ぶため定義できない |

## 4. まだ書けないもの

段階33 で、通常の Ruby プログラム 17 本（`tests/spinelean_survey/`）を `check` に通した。そのまま通ったのは 0 本で、3 節の書き換えで通るようになったものが 11 本（`tests/spinelean_survey/rewritten/`。CRuby・Spinel・意味論で一致）、機能を追加しないと書けないものが 6 本だった（`$CRUBY harness/spinelean_survey.rb [DIR]` で再実行できる）。

段階34 でよく使う組み込みメソッド（Array の `<<`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`、Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`、String の `split`・`upcase`・`downcase`・`reverse`・`chars`・`ord`・`include?`・`empty?`・`*`）を追加し、そのまま通るのが 4 本（`reverse_str.rb`・`wordcount.rb` が新たに通過）、書き換えを含めて通るのが 14 本になった（`caesar.rb` は `each_char` を `chars.each` に書き換えて通過）。機能追加が必要なのは 3 本（`each_slice`・`format`・`Struct`）となった。

段階35 でブロック付きの `upto`・`downto`・`each_char`・`each_slice`（配列）を追加し、`each_slice.rb` も書き換えで通るようになった（Range の `each_slice` と `each_with_object` は未対応のため、配列に集めてから分割し、外側の変数に集める）。書き換えを含めて通るのは 15 本、機能追加が必要なのは 2 本（`format`・`Struct`）になった。

段階41 で `Struct` を追加し、`struct_point.rb` がそのまま通るようになった。機能追加が必要なのは 1 本（`format`）になった。
段階49 で `format`・`String#%` を追加し、`format.rb` に残ったのは `255.to_s(2)`（基数付きの `to_s`）の行だけとなった。

段階38 で Symbol・定数・多重代入を追加し、そのまま通るのが 7 本になった（`symbols.rb`・`multi_assign.rb`・`matrix.rb` が新たに通過）。

段階39 でデフォルト引数・`is_a?`・`raise`・`rescue`・`ensure` を追加し、そのまま通るのが 8 本になった（`rescue_div.rb` が新たに通過）。
`rescue => @x` のように例外をインスタンス変数で受ける書き方は、Spinel のバグ（`reports/2026-12-02-rescue-ivar-reference.md`）により Spinel 側で nil のままになるため、ローカル変数で受けるのがよい。

段階78 で `Array#shift` を追加し、そのまま通るのが 13 本になった（`queue_sim.rb` は `shift` と `until` だけが残っており、ここで通るようになった）。

書き換えでは済まない機能、または書き換えで済むがよく使う機能は次のとおり。

- 段階38 で Symbol・定数・多重代入を実装した。未対応なのは、`A::B` 形式の定数・定数の再代入・`*` を使う多重代入・左辺が変数でない多重代入（`xs[i]`・`obj.x`・入れ子）・多重代入の結果を使う式・識別子でない Symbol（`:"a b"`・`:+`）・Symbol の大小比較
- 段階41 で `Struct` を実装した（`P = Struct.new(:x, :y)`・`do ... end` 内の `def`・`class P < Struct.new(...)`・`==`・`to_a`・表示）。段階42 では Struct の `to_h`・`members`・`each`（ブロック付き）、`Data`（`P = Data.define(:x, :y)`・`P.new(1, 2)`・メンバー順の `P.new(x: 1, y: 2)`・`==`・`to_h`・`with(y: 3)`・表示）、`module M`（インスタンスメソッドの `def` のみ）、クラス・Struct・Data 本体での `include M`・`is_a?(M)` を実装した。段階43 でモジュール関数（`def self.f` と `M.f(...)`）・モジュール本体の定数と `M::K`・`include Comparable`（`def <=>` を書くと `<`・`<=`・`>`・`>=`・`==`・`between?`・`clamp(lo, hi)` が使える）・組み込みの `<=>` を実装した。段階44 で `include Enumerable` を実装した（引数なしの `def each` を書くと、`to_a`・`map`・`select`・`reject`・`filter_map`・`partition`・`take_while`・`drop_while`（段階68）・`find`・`find_index`・`include?`・`count`・`sum`・`min`・`max`・`sort`・`inject`・`each_with_index`・`each_with_object`・`first`・`take`・`any?`・`all?`・`none?` などが使える。`each` は `yield` に値を1つだけ渡す。2つ渡したいときは `yield [a, b]` とする）。未対応なのは、`keyword_init:`、Struct・Data の継承、メンバー順と異なる `P.new(y: 2, x: 1)`、Comparable・Enumerable を include したクラスの継承、Struct や Data への include、`clamp(range)`、Enumerable の `min(n)` など、Float を足す `sum`、自前クラスの再オープン
- 段階45 で Enumerable の `min_by`・`max_by`・`sort_by`・`group_by`・`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・`reverse_each` と、Array・Range の `each_with_object(memo) { |x, memo| ... }`、Integer の `(a..b).step(s) { ... }`・`a.step(b, s) { ... }` を実装した。`sort_by` は、キーがすべて異なる Integer またはすべて異なる String の場合に限る（同じキーがあると CRuby での並び順が決まらない）。`group_by`・`tally`・`uniq` のキーは Hash と同じく Integer・String・Symbol。`size` を定義したクラスの `each_slice`・`each_cons` は未対応。Float の `step` は段階47 で実装した
- 段階46 から、組み込みの Array・Range・Hash でも Enumerable メソッド（`sort_by`・`min_by`・`max_by`・`group_by`・`tally`・`uniq`・`partition`・`filter_map`・`flat_map`・`each_cons`・`find`・`find_index`・`any?`・`all?`・`none?` など）が使える（Enumerable 本体が `each` を呼んで動作する）。Hash ではブロックに `[k, v]` のペア配列が1つ渡される（`|k, v|` で分解して受け取れる）。Hash の `each_with_index`・`each_with_object`・`inject` も使える（段階47 から `h.each_with_object(memo) { |(k, v), memo| ... }` と書ける）。Array の `reverse_each`・`to_h`、Hash の `to_h`・`min`・`max`・`sort` は未対応（Array の `take_while` と `drop_while` は段階68、ブロック付きの Array の `uniq` は段階77 で実装した）
- 段階47 で Float の `step`（`1.0.step(2.0, 0.5) { |x| ... }`・`(1..2).step(0.5) { ... }`。CRuby と同じく回数を先に計算し、`i` 回目の値は足し込まず `i * 幅 + 始まり` で計算する）、`zip`（引数は 0〜3 個の配列）、`minmax`、`minmax_by`、入れ子のブロック引数分解 `|(k, v), memo|`・`|(a, b)|` を実装した。さらに深い入れ子 `|(a, (b, c))|` と `*` は未対応
- 段階48 で、組み込みの `each`・`map` などに `|a, b|` のように引数2つ以上のブロックを渡して配列を分解する書き方（`[[1, 2]].map { |a, b| a + b }`。足りない引数は nil、余った要素は捨てる）、`chunk_while`・`slice_when`（`xs.chunk_while { |a, b| b == a + 1 }.to_a` のように直後に `.to_a` を付けた場合のみ。ブロック内の `break` は未対応）、全要素が String の配列に対する `min`・`max`・`minmax`・`sort`（辞書順）を実装した。Integer と String が混在する配列の `min` などや、Hash の `each { |pair| ... }`（引数1つのブロックにペアを渡す書き方）は未対応
- 段階50 で Enumerator を実装した。ブロックを必要とする組み込みメソッドをブロックなしで呼ぶと Enumerator が返り、`xs.each_with_index.map { |x, i| ... }`・`xs.map.with_index(1) { |x, i| ... }`・`xs.each_slice(2).to_a`・`4.times.map { |i| ... }`・`"abc".each_char.with_index { ... }` のように `map`・`to_a`・`with_index` などへつなげられる。`chunk`（`xs.chunk { |x| ... }.to_a`。`chunk_while` と同じく `.to_a` を付けた場合のみ）と、Integer と Float が混在する配列の `min`・`max`・`sort` も実装した。未対応なのは、`size`、`Enumerator.new { |y| ... }`、`p` で Enumerator を出力する記述、`map` などの Enumerator に直接 `each { ... }`・`each_with_index { ... }` をつなぐ書き方（`map.with_index { ... }` と書ける）、`chunk { ... }.each { ... }`（`.to_a.each { ... }` と書ける）。`step` の Enumerator は段階81 で実装した
- 段階81 でブロックなしの `step` を実装した。`1.step(9, 2).to_a`・`(1..10).step(3).map { ... }`・`(1..10) % 3`・`1.step(20, 4).size`・`.last(2)` のように Enumerator::ArithmeticSequence を作って使える（`begin`・`end`・`step`・`exclude_end?`・`==` も CRuby と同じ。Spinel は配列を返すため、これら5つと `next`・Float 列の `first` は Spinel と異なる。`reports/2026-12-04-arith-seq-array.md`）。未対応なのは、終わりのない `1.step`、`step(by: 2, to: 9)`、Float が絡む `last`
- 段階51 で外部イテレータの `next`・`peek`・`rewind` と、ブロック付きの `loop do ... end` を実装した。`loop` は StopIteration で終了するため、`a = xs.each` から `loop do ... a.next ... end` で1つずつ取り出せる（例: `tests/programs/enumerator_next.rb` の2つの列のマージ）。未対応なのは、Hash の Enumerator と配列の `each_slice`・`each_cons` の Enumerator に対する `next`、`x = loop do ... end` のように戻り値を使う `loop` が StopIteration で終わる場合（戻り値は StopIteration#result。`break v` で返す書き方は使える）、`e.result`、ブロックなしの `loop`
- 段階39 で例外を実装した。未対応なのは、引数なしの `raise`（`rescue` の `else` と `retry` は段階41 で実装）・`e.class`・`e.inspect`・`p e`・`e.backtrace`、Spinel モードで整数オーバーフロー（RangeError）を `rescue` する記述（意味論の対象外）
- 段階49 で `format`・`sprintf`・`printf`・`String#%`・`print` を実装した。未対応なのは、`%e`・`%g`・`%c`・`%p`・`#` フラグ・`*` の幅指定・`%<name>d`・`%{name}`・`1$`、負の数を符号フラグなしで `%x`・`%o`・`%b` に渡す記述（CRuby は `..f01` のように出力する）、`%d` に文字列を渡す記述、`%f` の無限大・NaN、左辺が文字列リテラルでない `s % [a, b]`（配列を渡す場合。値を1つ渡す `s % x` は読み込む）、引数なしの `print`、`Integer#to_s(base)`
- Array の `compact` など（`index`・`delete`・`uniq`・`-` は段階77、`shift` は段階78、`unshift`・`prepend`・`insert` は段階79、`rotate`・`rotate!` は段階80 で実装）、NaN と -0.0 を Hash キーや `uniq`・`-` の要素にする記述（段階79）、String の `<<`（破壊的変更）・大小比較・正規表現

ファイル内で定義していないメソッドをレシーバなしで呼ぶ記述（`rand`・`gets`・未定義の `foo`）は読み込まない（段階33。`format`・`print` などは段階49 から読み込む）。
以前は意味論で NoMethodError にしていたが、CRuby では Kernel メソッドが動いたり NameError になったりして食い違うためである。
