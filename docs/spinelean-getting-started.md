# はじめての spinelean の Ruby

[English](spinelean-getting-started.en.md) | 日本語

spinelean の Ruby は、CRuby と Spinel の両方で動く Ruby のサブセット。このサブセットで書いた Ruby ファイルについて、「このファイルを実行すると、こう出力する」という定理と、メソッドごとの仕様を示す定理を Lean で証明できる。
この文書は、通常の Ruby コードを spinelean の Ruby に通すまでの手引き。仕様証明の書き方は [spinelean-spec-guide.md](spinelean-spec-guide.md)、何が証明済みで何を信頼しているかは [trust-boundary.md](trust-boundary.md)。

## 1. 流れ

```sh
cd lean && lake build && cd ..                 # 最初に1回
bin/spinelean check my.rb                          # spinelean で読めるか・意味論で挙動が定まるか
bin/spinelean run   my.rb                          # CRuby・Spinel・意味論で実行して比べる
bin/spinelean add   my.rb MyProg                   # 定理の対象にして、全体の出力の定理を証明する
bin/spinelean add   my.rb MyProg --by-spec         # 計算が重いとき。主張とひな形だけを作り、仕様の証明を手で書く
```

`check` は、spinelean の Ruby に収まらない箇所を**まとめて**検出し、行番号・説明・書き換え案つきで表示する。

```
$ bin/spinelean check tests/spinelean/many_problems.rb
spinelean: tests/spinelean/many_problems.rb は spinelean の Ruby の外です（6 か所）
  4 行目: `A::B` の形の定数（`RbConfig::SIZEOF` など。Float の定数と `Math::PI`・`Math::E` は書けます）はまだありません
       4 | LIMIT = RbConfig::SIZEOF
         → トップレベルに `LIMIT = 10` のように代入した定数を使ってください
  ...
  27 行目: ブロックつきの `each_with_object` は spinelean の Ruby にありません
      27 | [1, 2].each_with_object([]) { |x, acc| print x }
         → `each` と外のローカル変数で書けます
```

1つの文の中に読めない箇所が2つあれば、先に見つかった1つだけを表示する。修正してから `check` をもう一度実行する。

## 2. 書けるもの（おおまかに）

細かい対応は対応状況の一覧 [`docs/coverage/features.md`](coverage/features.md) と `docs/decisions/` を参照する。

- 値: Integer（CRuby は多倍長。Spinel は int64。int64 の外の整数リテラルと、Spinel がコンパイル時に Bignum と決める整数リテラルどうしの `**`・`<<`（`2 ** 70` など）は Bignum になる。実行時の計算が int64 をあふれると RangeError で、Spinel が Bignum に昇格しうる形は意味論の対象外）、Float、String（UTF-8。`b`・`byteslice` などで作る壊れた UTF-8 と ASCII-8BIT のバイト列も値にあり、`valid_encoding?` で調べられる）、Symbol（`:name` 形式）、`true` / `false` / `nil`、Array、Hash（キーは Integer・String・Symbol・nil・true・false・Float と、それらを要素にする Array・Set。Float は NaN と -0.0 を除く）、Range（`a..b`・`a...b`）
- 式と文: ローカル変数、トップレベル定数（`LIMIT = 10` のように1回だけ代入し、メソッド内からも読める）、多重代入（`a, b = b, a + b`・`a, b = xs`。左辺は変数のほか、`xs[i]`・`o.x`・`(a, b)`・`*r` も書ける）、複合代入（`+=` など、`||=`）、`if` / `unless` / `elsif` / 三項演算子 / 後置の `if`・`unless`、`case/when`（値・範囲・クラス・正規表現・変数）、パターンマッチ `case/in`・`expr in pat`・`expr => pat`（値・配列・Hash・find パターン、`=> x` での束縛、ガード、`^x`、`deconstruct`・`deconstruct_keys`）、`while` / `until` / `begin ... end while`、`for x in c`（`for a, b in c` も）、`&&` / `||` / `!`、単項の `-x`・`+x`（Integer・Float・String。`s = +""` の形も）・`~n`（Integer）、安全参照 `x&.m(...)`、式展開 `"#{x}"`、グローバル変数 `$count`（代入の前は nil。Ruby があらかじめ定めるものは、`$stdout`・`$stderr`（差し替えも）・`$~`・`$1`・`$!`・`$/` などだけ）
- メソッド: トップレベルの `def`（必須引数、後ろにデフォルト値付き引数 `def f(a, b = a + 1)`、可変長引数 `*r`、`&blk`）、代入のメソッド `def x=(v)`・`def self.x=(v)`、`*r` の後ろの必須引数 `def f(*r, last)`、呼び出しの splat `f(a, *xs)`（組み込みのメソッド・`yield`・`super`・`return` でも）、再帰、`return`、`yield` / `block_given?`、`alias g f`・`alias_method :g, :f`（前に `def f` と書いたメソッドと、継承したメソッドを写す）、条件・繰り返し・式・メソッドの中の `def` と `class`（最後に動いた定義が効く）、`method(:f)` と `call`、`catch` / `throw`
  - トップレベルの `def` は Object のメソッドになるので、組み込みのメソッドと同じ名前（`puts`・`format`・`size`・`call` など）は、組み込みの挙動が変わらないとファイルの中で言えるときだけ使える。全オブジェクトが持つ名前（`to_s`・`class` など）や、Ruby が値に対して暗黙に問い合わせる名前（`to_ary`・`to_str` など）は使えない。該当すると `check` が別の名前（`my_to_ary` など）を案内する
  - クラス・モジュール・Struct の本体からトップレベルメソッドや組み込みの `format`・`loop` などをレシーバなしで呼ぶ場合、self のクラスが同名のメソッドを持ちうるとき（Struct 本体内の `sum`、モジュール関数内の `name` など）は読み込めない。`check` がどちらの名前を変えるべきかを案内する（docs/decisions/2026-12-04-receiverless-calls.md）
- 例外: `raise "m"`・`raise C`・`raise C, m`・`raise C.new(m)`・`raise e`（C は組み込み例外クラス。`Math::DomainError` も書ける）、`begin ... rescue C1, C2 => e ... rescue => e ... ensure ... end`、メソッドやブロックの本体に書く `rescue`・`ensure`、`x rescue y`、引数なしの `raise`、`cause: x` をつけた `raise`（`raise e` を除く）、`$!`、`e.message`、`e.cause`、`p e`。`x.class`（`p`・`puts`・`name`・`==`。`TypeError` のようなクラスの名前との比較は `is_a?` で書く）。クラス判定 `x.is_a?(C)`・`x.kind_of?(C)`（組み込みのクラス・モジュールと、ファイル内で定義したクラス）
- クラス: `class C`、`initialize`、インスタンス変数、`attr_reader` / `attr_writer` / `attr_accessor`。継承 `class C < P`（P はファイル内で前に定義したクラスまたは例外クラス。`Array`・`Hash`・`String`・`Range`・`Numeric`・`BasicObject` も、決まった形なら継承できる）・`super`（モジュールのメソッドの中と、ブロックを渡す形も）・独自例外クラス（`class MyError < StandardError; end`。本体に `initialize`・メソッド・`message`・`to_s` も書ける）、開き直したクラス、`prepend M`、`undef`・`undef_method`・`remove_method`、`method_missing`・`respond_to_missing?`、`C.instance_methods(false)`・`C.method_defined?(:f)`（どれも、同じに動くと文面から言い切れる形だけ）と、Integer・Float・String を開いてメソッドを追加する構文（`class Integer; def gcd(other) ... end; end`。意味論の組み込みメソッドと同じ名前は追加できない）も書ける。1つのオブジェクトに足すメソッド `def o.f`（`o` はローカル変数か定数で、このファイルのクラスか `Object` の `new` で作ったもの）と、トップレベルの `self`（表示は `main`）も、読む前に書き換えて読む
- ブロック: `each`・`map`・`times`・`each_pair`・`select`・`filter`・`reject`・`sum`・`count`・`inject`・`reduce`・`each_with_index`、Integer の `upto`・`downto`、String の `each_char`、Array の `each_slice`、`next` / `break`、`proc` / `lambda` / `Proc.new` と `call`、`&` で Proc を渡す呼び出し。引数は既定値 `|a, b = 1|`、`*r`、分解 `|a, (b, c)|`、`&b`、ブロックの中だけの変数 `|x; y|`、`it`、キーワード引数 `|a, k: 1, **opts|` も書ける。self を替えて動かす `o.instance_exec(x) { ... }`・`o.instance_eval { ... }`、Method の値 `m = o.method(:f)`（`call`・`arity`・`owner`・`unbind`・`&m`・`==`・`>>`・`inspect`・`source_location` など）も書ける
- Struct・Data・module: `P = Struct.new(:x, :y)`、`P = Data.define(:x, :y)`（ブロックの中の `def self.f` と `P.members` も）、`module M` の `def`・`def self.f`・定数と `M::K`、`include M`・`include Comparable`・`include Enumerable`。モジュール・クラスの中のクラス・モジュール（`M::C`）、モジュールの中の `include`・`attr_reader`、`extend M`、`module_function`、`extend self`、クラス自身のインスタンス変数（`def self.f` の中の `@x`）、モジュールの本体に書いた文（`@table = {}`・`register(:a)` など。後ろに書いた定義が見えるかもしれない文は除く）も、読む前に書き換えて読む（`const_get`・`ancestors` などがあるファイルは除く）
- Enumerable と Enumerator: 組み込みの Array・Range・Hash と `include Enumerable` したクラスで `map`・`select`・`sort_by`・`group_by`・`tally`・`chunk_while`・`each_slice`・`zip` など。ブロックなしで呼ぶと Enumerator が返り、`with_index`・`next`・`peek`・`size` などにつなげられる。`Enumerator.new { |y| ... }`（出力や例外があってもよい。`next`・`feed` は続きから1つ進む）と、`return to_enum(:each) unless block_given?`（`enum_for` も）。`step`（Integer・Float・終わりのない形も）と `loop do ... end`
- 終わるときの処理と `defined?`: `at_exit { ... }`・`END { ... }`（後に頼んだものから動く）、`exit`・`abort`・`SystemExit`（終了の状態は 0 か 1。`exit!` は書けない）、`defined?(X)`・`defined?(o.f)` など（定数やメソッドを実行時に作るファイルを除く）、文面の決まった `eval("...")`
- Fiber: `Fiber.new { ... Fiber.yield v ... }` と `resume`・`alive?`。`Fiber.yield` は、本体の `if`・`case`・`while`・`begin`・`loop`・`times`・`each` などの中か、本体から呼ぶ同じクラスのメソッドの中に書く。`Fiber.current`・`Fiber[:key]`・`transfer`・`Fiber#raise`・`Fiber#kill` も使える
- Thread: 作ってすぐに `value`・`join` で待つスレッドと、本体が外を書き換えず出力もしないスレッド（同じ `Mutex` の `synchronize` の中の `n += 1`、1本が積んで1本が `pop` で取り出す `Queue`、1本だけが書き込む配列・Hash、番号ごとに1本だけが書く `out[i] = x`、同じ `Mutex` の中の `out << x`（後で `out.sort`・`out.size` のように並びによらない値だけを使うもの）は書ける）。どの順に切り替わっても結果が同じだと文面から言えるファイルだけを読む。そのことは Lean の証明ではなく、読むときの判定とテストで支える（[trust-boundary.md](trust-boundary.md)）
- Math: `Math.sqrt`・`exp`・`log`（`Math.log(x, b)` も）・`log2`・`sin`・`cos`・`ldexp`・`frexp`・`hypot`・`atan2`・`tan`・`atan`・`asin`・`acos`・`sinh`・`cosh`・`tanh`・`asinh`・`acosh`・`atanh`・`cbrt`・`log10`・`log1p`・`expm1`・`erf`・`erfc`・`gamma`・`lgamma` と `Math::PI`・`Math::E`。exp・log・log2・sin・cos・tan・atan・asin・acos・hypot・atan2 は、結果が丸めの境目のすぐ近くにあると「意味論の対象外」になる（libm の誤差で CRuby の値が決まらないため。docs/decisions/2026-12-15-math-functions.md・2026-12-15-math-module.md・2026-12-21-math-tan-atan-asin-acos.md）。sinh から後ろの関数は、glibc の計算の結果が真の値を正しく丸めた値と同じになる引数だけ値が決まり、整数でない引数の gamma と負の引数の lgamma は対象外。lgamma と frexp の引数はリテラル・定数・ローカル変数だけ（docs/decisions/2026-12-22-math-libm-rest.md）
- ファイルを分けること: トップレベル（と、トップレベルの `if`・`begin` の中）の `require_relative "lib/a"`。`if __FILE__ == $0` も書ける。最初に動かすファイルを `bin/spinelean` に渡すと、読み込むファイルも一緒に読む
- そのほかのクラスとライブラリ: `Marshal.dump`・`Marshal.load`（結果はバイト列の String。自作のクラス・Struct・Data のオブジェクトもよい）、`StringIO`（`require "stringio"`）、`StringScanner`（`require "strscan"`）・`OpenStruct`（`require "ostruct"`）・`JSON.generate`・`to_json`・`JSON.parse`（`require "json"`）・`Monitor`・`Forwardable` の主なメソッド、`Set`、`Thread::Mutex`・`Thread::Queue`・`SizedQueue`・`ConditionVariable`・`MonitorMixin`、Rational・Complex、正規表現と MatchData
- 組み込みメソッド（レシーバ付き）: クラスによって使えるメソッドが異なる。下は主なものだけで、ほかにも多くのメソッドに対応している（`nil?`・`dup`・`**`・`divmod`、Array の `compact`・`sort!`・`+`、String の `center`・`insert`・`upcase!`・`<` など）。全体は [`docs/coverage/features.md`](coverage/features.md) を見る。未対応の組み合わせは `check` が「意味論の対象外」と通知し、書き換え案があれば表示する
  - Array: `length`・`size`・`[]`・`[]=`・`push`・`<<`・`pop`・`first`・`last`・`empty?`・`include?`・`reverse`・`join`・`sum`・`count`・`min`・`max`・`sort`・`to_s`・`inspect`、`shift`・`unshift`・`prepend`・`insert`
  - Hash: `[]`・`[]=`・`fetch`・`key?`・`has_key?`・`include?`・`member?`・`delete`・`keys`・`values`・`empty?`・`length`・`size`・`count`・`to_s`・`inspect`
  - String: `length`・`size`・`[]`・`to_i`・`to_s`・`inspect`・`reverse`・`upcase`・`downcase`・`split`（引数なしか区切り文字の String 1つ）・`chars`・`empty?`・`include?`・`ord`、`+`・`*`・`==`・`!=`・`<=>`・`<` などの大小比較
  - 書き換えできる String: `String.new`・`String.new(s)`・`s.dup`・リテラルに書いた `+"..."` で作り、`<<`（String と 0〜127 の Integer）・`concat`・`prepend`・`replace`・`clear` で書き換える。リテラルや `"a" + b`・`"#{x}"` の結果はそのままでは書き換えられない（`+"..."` か `dup` で作り直す）。`s == "a"`・`"a" == s`・`"a" + s`・`s * 3` のように、比べる・つなぐ・繰り返すときは書き換えできる String を左右どちらに書いてもよい（`s % x` はまだ）
  - Integer・Float: 四則演算と比較、`to_s`・`to_f`・`to_i`・`floor`・`ceil`・`round`・`truncate`（Float は桁数指定も可能）、Integer の `even?`・`odd?`・`zero?`・`abs`・`chr`（印字可能な ASCII と `\n` など名前付きの制御文字）
  - Symbol: `==`・`!=`・`to_s`・`to_sym`・`inspect`・`length`・`size`（String の `to_sym` も含む）、`case/when` の `when :a`
  - Range: `include?`・`member?`・`cover?`・`===`・`first`・`last`・`sum`・`count`・`min`・`max`。端は数と String のほか、`<=>` を定義したオブジェクト・Symbol・Time もよい
- 出力: `puts`・`p`・`print`・`printf`（`p`・`puts` は自分で定義したクラスのオブジェクトも CRuby と同じ形で出す）。書式指定は `format`・`sprintf`・`"%05.2f" % x`・`"%d-%d" % [a, b]`（`%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%e`・`%g`・`%a`・`%c`・`%p`・`%s`・`%%` と、フラグ `-`・`0`・`+`・`#`・空白、幅、精度、`%1$s`・`%<n>d`・`%{n}`）

## 3. ふつうの Ruby からの書き換え

`check` が出す書き換え案と同じもの。いずれも `tests/spinelean/rewrites.rb` を使い、CRuby・Spinel・意味論が一致することを `make check` で確かめている。

| 通常の Ruby | spinelean の Ruby での書き方 |
|---|---|
| `s << t`（String） | `s = s + t` |
| `RbConfig::SIZEOF` などの `A::B`（`Float::INFINITY`・`Math::PI` などは書ける） | トップレベルに代入した定数（`LIMIT = 10`） |
| `puts` や代入をする `def hash`・`def eql?` | 値を返すだけの `hash`・`eql?`。Ruby が呼ぶ回数と順は決まっていないため、出力や中身を変えるものは扱えない。`def to_s` は、呼ばれる場所が文面からわかれば書ける |

## 4. まだ書けないもの

`tests/spinelean_survey/` に、ふつうに書いた Ruby プログラムが 17 本ある。2026-12-19 時点で、そのまま通るのは 15 本。
残りの 2 本（`bank.rb`・`caesar.rb`）も、3 節の書き換えをした `tests/spinelean_survey/rewritten/` の版は通る
（`$CRUBY harness/spinelean_survey.rb [DIR]` で確かめられる）。

次のものはまだ書けない（2026-12-19 に `bin/spinelean check` で確かめた）。`check` が「spinelean の Ruby の外」と知らせるものと、読めるが実行すると「意味論の対象外」で止まるものがある。

- 定数と代入: `RbConfig::SIZEOF` などの `A::B`（Float の定数と `Math::PI`・`Math::E`、モジュールの本体で代入した `M::K` は書ける）、`const_get` や `defined?` のあるファイルでの定数の再代入
- 引数: 組み込みのメソッドのキーワード引数の一部（`shuffle(random: r)` など。`round(half: :even)`・`lines(chomp: true)`・`format("%<n>d", n: 3)`・`Rational(s, exception: false)` は書ける）、キーワード引数を受け取るメソッドを `parameters`・`arity`・`method(:f)` で調べるファイルの、呼び出し先が文面から決まらないキーワード引数（調べないファイルなら書ける）、引数の数に上限のないメソッドへの8個を超える要素の splat（`f(*xs)`。読めるが、8個を超えると意味論の対象外で止まる）
- クラス: 自分で定義したクラスの再オープンのうち、間の文が前の定義のメソッドを使うもの（定義だけが並ぶファイルなら書ける）、メンバーの順と違う `P.new(y: 2, x: 1)`（Data）、`inspect`・`hash`・`===` などを自分のクラスで定義すること（`+`・`!`・`=~` などの演算子と `to_s` は、`step` のように組み込みのメソッドが中で呼びうる書き方がなければ定義できる。`sum`・`inject(:+)`・`sort` は一緒に使える）
- 組み込みメソッド: `C.new` をクラスの値から呼ぶこと（`x.class.new`）、`object_id` を数や文字列として使うこと（2つを比べるのと、Hash のキーにするのは書ける）、`initialize` の外でインスタンス変数を代入しないクラスのオブジェクト（値オブジェクト）を Hash のキーにすること、キーに同じ値がある `sort_by`、Integer と String がまざった配列の `min` など
- ブロック: キーワード引数を持つ proc のうち、配列に入れるなどで呼び出す所が文面から決まらないもの（既定値・`*r` だけなら書ける）、中身が実行時に決まる文字列の `eval`・`class_eval`
- Enumerator: `y` を保存したりほかのメソッドに渡したりする `Enumerator.new`、`Enumerator.new` を `with_index`・`cycle` などでつないで、引数やメソッドの値で受け取ったものに対する `next`（直接つなげたものと変数に入れたものは書ける）、`to_enum` で作った Enumerator の `size`、Hash の Enumerator と配列の `each_slice` の Enumerator に対する `next`、変数に入れたブロックなしの `loop` の `size`
- Fiber: `map` などのブロック・ほかのオブジェクトのメソッド・再帰するメソッドの中の `Fiber.yield`、Fiber が呼ぶメソッドの中の `transfer`、動いている Fiber の `kill`、`inspect`
- Thread: 同じ番号や要素の並びを2本以上で書き換える配列・Hash、2本以上が積むか取り出す `Queue`、`Mutex` なしの `n += 1`、待つ前に本体が読むものを書き換えること、`ConditionVariable`・`SizedQueue`・`Monitor` で待ち合うスレッド、`kill`・`priority=`・時間切れつきの `join`
- 例外: `raise` した例外の `backtrace`・`full_message`、Spinel モードで整数のオーバーフロー（RangeError）を `rescue` すること
- 出力: `stringio` を require するプログラムの引数のない `print`
- リテラルや式展開の結果の String をそのまま書き換えること（`s << t` など。Spinel ではリテラルが凍結していて FrozenError になる。`+"..."` か `dup` で作り直す）
- `$_`・`$0` など Ruby があらかじめ定めるグローバル変数
- ファイル内で定義していないメソッドをレシーバなしで呼ぶこと（`rand`・`sleep`・意味論にないライブラリの `require`・未定義の `foo`）。
  CRuby では Kernel のメソッドが動いたり NameError になったりして食い違うので、読み込まない

`rescue => @x` のように例外をインスタンス変数で受ける書き方は、Spinel のバグで Spinel 側では nil のままになる。ローカル変数で受けるのがよい。
