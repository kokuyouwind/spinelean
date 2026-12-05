# 意味論の段階ごとの範囲

[信頼の境界](../trust-boundary.md) の「テスト済み」の続き。意味論の段階ごとの範囲、意味論の対象外にしたもの、確かめるテストプログラム。

## 意味論の Integer（docs/decisions/2026-11-29-minimal-subset.md）

- **CRuby モード**: 多倍長（Lean の `Int`）
- **Spinel モード**: 符号付き64bit。`+ - * / %` と単項 `-` の結果が範囲外なら `RangeError`。
  `/` `%` は両モードとも床除算
- **Spinel モードの意味論の対象外**: int64 を超える整数リテラル（Spinel は Bignum にする）。評価器は `outOfModel` を返す。
- **Spinel の「増えるローカル変数の自動 Bignum 昇格」も意味論の対象外**（docs/decisions/2026-11-30-while.md）:
  Spinel モードで `while` を含むプログラムが整数のオーバーフロー（`RangeError`）を起こしたら `outOfModel` にする
  （`spinelPromotion`）。どの変数が昇格するかは Spinel の静的解析しだいなので、意味論では真似ない。
  `while` を含まないプログラムでは昇格は起きないことを確かめたが、証明やテストで保証しているわけではない

## 意味論の String（docs/decisions/2026-11-30-string.md）

- 不変で ASCII だけ。ASCII でない文字列リテラルは `ast.rb` が読まず、意味論も `outOfModel`
- 入れたのは リテラル、式展開、`+`（連結）、`==` / `!=`、`length`、`[]`（Integer 1つ）、`Integer#to_s`、`String#to_i`（10進）。
  Ruby にあっても範囲外の組（`String#*`、比較、`nil.to_s`、`s[i, n]` など）は `outOfModel`
- `puts` は改行で終わる文字列に改行を足さない（`Value.putsLine`）
- **`String#to_i` の Spinel モードの対象外**: `0d` / `0D` の接頭辞（CRuby は10進の接頭辞として読み、Spinel は 0）。
  int64 を超える値は、Spinel と同じく Spinel モードで `RangeError`
- テストプログラム: `string_basic.rb`、`string_to_i.rb`、`string_type_error.rb`、`string_int_type_error.rb`、`string_nil_index.rb` と
  目標プログラム `fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb`

## 意味論の値オブジェクト（docs/decisions/2026-11-30-value-object.md）

- ヒープも同一性もない値 `Value.obj`。継承・再オープン・入れ子のクラス・予約したメソッド名・組み込みのクラス名は扱わない
- インスタンス変数への代入は initialize の中だけ。initialize の中の `self`、オブジェクト同士の `==`、オブジェクトの `puts` / 式展開、
  クラスに書いていないメソッドの呼び出しは `outOfModel`
- **Spinel モードの対象外**: 定義より前の `C.new`（Spinel はコンパイル時にクラスを解決するので NameError にならない）
- テストプログラム: `object_basic.rb`、`object_arity.rb`、`object_overflow.rb`、`object_undefined_class.rb` と目標プログラム `fraction.rb`、`linked_list.rb`

## 意味論のヒープ・Array・ブロック（docs/decisions/2026-11-30-heap-array-block.md）

- ヒープは番地の並び（消さない）。`attr_writer` / `attr_accessor` があるか、initialize の外でインスタンス変数に代入するクラスだけヒープに置き、
  ほかは段階3の値オブジェクトのまま
- Array は `size`・`length`・`[]`・`[]=`・`push`・`pop` だけ。異なる配列同士の `==`（要素で比べる）と、ほかのメソッドは `outOfModel`
  （段階75 で、異なる配列同士の `==` は要素で比べるようにした。両方が NaN の Float と、Comparable を include したクラスのオブジェクトを
  比べる組だけ `outOfModel`。`docs/decisions/2026-12-03-array-eq.md`。テストプログラム `array_eq.rb`。段階76 で、異なる Hash 同士の
  `==` も組で比べるようにした。`docs/decisions/2026-12-03-hash-eq.md`。テストプログラム `hash_eq.rb`）
- 段階77 で、`index`（`find_index` と同じ本体）・`delete`（ブロックなしは `rb_ary_delete` と同じく `e == x` で比べ、Float を含む比べ方は
  `outOfModel`。ブロックつきは見つからないときだけブロックを呼ぶ）・ブロックつきの `uniq`（要素が1つ以下ならブロックを呼ばずに写し）・
  配列どうしの `-`（要素がどれも Integer・String・Symbol・nil・true・false のときだけ。ほかは `outOfModel`）を足した。
  `docs/decisions/2026-12-03-array-index-delete-uniq.md`。テストプログラム `array_index_delete.rb`
  （段階90: ブロックつきの `uniq` も `each` と同じく毎回いまの長さと `i` 番目を読み直す（CRuby の `ary_add_hash_by`）。意味論は
  段階46 からそうなっていたことを `uniq_mutating.rb` で確かめた。`docs/decisions/2026-12-05-uniq-mutating-block.md`）
  （段階91: Range・Hash・`include Enumerable` の `uniq` は Enumerable#uniq の本体が `each` でブロックを呼ぶ。値が1つ以下でもブロックを
  呼ぶ（Array#uniq と違う）。状態を変えるブロックでも CRuby・Spinel と一致することを `uniq_range_hash.rb` で確かめた。意味論は変えていない。
  `docs/decisions/2026-12-05-uniq-range-hash-enum.md`）
- ブロックは `each`・`map`・`times` に渡す、外に出ないものだけ。引数は0個か1個
- テストプログラム: `array_basic.rb`、`array_index_error.rb`、`block_basic.rb`、`object_mutable.rb` と目標プログラム
  `binary_search.rb`、`insertion_sort.rb`、`stack.rb`

## 意味論の yield（docs/decisions/2026-11-30-yield.md）

- ユーザー定義のクラスのメソッドに、外に出ないブロックを渡せる（`yield` で呼ぶ）。`block_given?`・`&blk`・`proc` / `lambda`・`next` / `break` は読まない
- ブロックなしで呼んだメソッドの `yield` は LocalJumpError。`yield` に配列を1つ渡し、ブロックの引数が2つ以上なら分解する（CRuby・Spinel とも確認）
- **spinelean の Ruby の外**: ブロックを使って自分を再帰で呼ぶメソッド。Spinel はコンパイルしない（制約。バグではない）が、意味論は検出せず CRuby と同じ結果を返す
- テストプログラム: `yield_basic.rb`、`yield_no_block.rb`、`yield_splat.rb`、`yield_heap.rb`、`yield_recursive.rb`（`spinel-refuses`）と目標プログラム `bag.rb`

## 意味論の block_given?・next・break（docs/decisions/2026-11-30-block-control.md）

- `block_given?`、ブロック（組み込み・`yield` で呼ぶもの）と while の中の `next` / `break`（値は0個か1個）、トップレベルの `def` へのブロックつきの呼び出し。
  `next` / `break` をブロックと while の外に書くと `harness/ast.rb` が `Unsupported` にする。`&blk`・`proc` / `lambda`・`return`・`redo` は読まない（`&blk`・Proc は段階8、`return` は段階12で足した）
- **CRuby と Spinel で一致を確かめたこと**（2026-11-30）: `each`・`map`・`times`・while の `next` / `break`（値つきを含む）、`yield` で呼ばれたブロックの
  `break` が「そのブロックを書いた呼び出し」だけを終えること（入れ子を含む）、`block_given?`、トップレベルのメソッドの `yield` とブロックなしの LocalJumpError
- **段階5との違い**: ブロックを使って自分を再帰で呼ぶ **トップレベルの** メソッドは Spinel もコンパイルする（コンパイルしないのはクラスのメソッドだけ）
- `yield` で呼ばれたブロックの `break` の行き先は `frames` の長さで決める（意味論の設計。差分テストで確かめた）
- テストプログラム: `block_control.rb`、`block_nested_break.rb`、`block_given_top.rb` と目標プログラム `search_break.rb`

## 意味論の Proc（docs/decisions/2026-11-30-proc.md）

- `proc { }`・`lambda { }`・`Proc.new { }`・`->(x) { }`、`p.call(...)`、`def m(&blk)`、`m(args) { ... }`（`m` が `&blk` を受け取るとき）、`m(args, &p)`。
  Proc の本体が参照する外側の変数は、Proc を作る時点でヒープのセルに移す（とらえられる変数は `harness/ast.rb` が Prism の depth から決める）
- **CRuby と Spinel で一致を確かめたこと**（2026-11-30）: 変数を参照でとらえること（作った後の代入も見える、2つの Proc が同じ変数を共有する、
  メソッドから返した Proc がメソッドの変数を持ち続ける、`times` のブロックの引数は回ごとに別の変数、while の中の変数は1つ）、proc の引数の数のゆるさと配列1つの分解、
  lambda の引数の数の ArgumentError、`next` で Proc の値を返すこと、lambda の `break`、`&blk` の受け渡し、インスタンス変数を読み書きする Proc
- **意味論の対象外**: 段階8〜13 は proc の `break`（CRuby・Spinel とも LocalJumpError か、`&blk` で渡したブロックなら呼び出しから抜ける）。
  段階14（`docs/decisions/2026-12-01-block-return.md`）から、`&blk` に書いたブロックの `break` はその呼び出しの値、受け止められない `break` は LocalJumpError、
  `&blk` に書いたブロックの `return` は呼び出しを書いたメソッドから戻る（トップレベルならプログラムを終える）。
  段階16（`docs/decisions/2026-12-01-proc-return-home.md`）から、`proc { }` で作った Proc の `return` も、作ったメソッド（か lambda）が動いていればそこから戻り、
  終わっていれば LocalJumpError、トップレベルで作ったものはプログラムを終える（呼び出しの印で決める）。Spinel モードでは、本体に `return` を含む proc を書いた
  Proc（`&blk` に渡すブロックを含む）の呼び出しを対象外にする（Spinel は proc・lambda の本体の中で作った proc の `return` をその proc から戻るだけにする。
  `reports/2026-12-01-nested-proc-return.md`）。`nil.call`、
  Proc の `call` 以外のメソッド、組み込みのメソッド（`each` など）に `&p` で渡すこと、値オブジェクトの initialize の中で Proc を作ること
- **読まないもの**（`harness/ast.rb` が `Unsupported`）: Proc の本体の `yield` と `block_given?`、`&blk` を受け取るメソッドの `yield` と `block_given?`、
  名前のない `&`
- **CRuby と Spinel の差**: Proc / lambda の本体の `block_given?` は、CRuby では外側のメソッドのブロックの有無、Spinel ではいつも false
  （`reports/2026-11-30-block-given-in-proc.md`。spinelean の Ruby は読まないので、テストプログラムには入れていない）
- テストプログラム: `proc_basic.rb`、`proc_lambda_arity.rb`、`proc_object.rb` と目標プログラム `closure_counter.rb`。
  段階13からランダム差分テストも Proc を作る（`docs/decisions/2026-12-01-fuzz-proc-float-floor.md`）

## 意味論の Float（docs/decisions/2026-11-30-float.md）

- 値は Lean のコアの IEEE 754 binary64 の論理モデル `Float.Model`（`@[extern]` を使わない定義）。両モードで同じ（Spinel モードでも Float はあふれず Infinity）
- 入れたのは リテラル（ソースの10進表記を意味論が正しく丸める）、`+ - * /`（Integer と混ざってよい。Integer は round-to-nearest-even で Float に）、
  比較（Integer と Float は正確に比べる）、単項マイナス、`Integer#to_f`、`Float#to_f`・`to_s`・`to_i`・`floor`・`ceil`・`round`（引数なし）
- **`Float#to_s` は自前の実装**（往復できる最短の数字の並びと、Ruby の固定小数点 / 指数表記の切り替え）。正しさは証明しておらず、差分テストで確かめる
- 段階9（docs/decisions/2026-11-30-float-mod-round.md）で `%`（CRuby の `flodivmod`。右辺が 0 なら ZeroDivisionError）と `round(ndigits)`
  （CRuby の `flo_round` と `round_half_up`）を足した。Spinel モードの負の桁数、
  Spinel モードで 0 でない値が `-0.0` になる場合は対象外。`**`・`Math`・文字列との変換などは読まない
- 段階15（docs/decisions/2026-12-01-do-while-round15.md）で、`round` の桁数が 15 以上で有理数の計算に入る場合（段階9では対象外）を、
  CRuby モードでは CRuby の `rb_flo_round_by_rational` の計算の手順（有理数の四捨五入、約分した分子・分母を Fixnum / Bignum で分ける
  `rb_int_fdiv_double`、BDIGIT 32 ビットの `big_fdiv_int`）を写して定めた。`big2dbl` は最近接偶数への丸めとして写す（bignum.c を読んで確かめた。
  差分テストでも確かめる）。Spinel モードでは対象外（Spinel は10進の文字列に直して丸める別の計算で、CRuby と違う値になることがある。
  `reports/2026-12-01-float-round-15-digits.md`）。テストプログラム: `float_round_digits15.rb`（known-diff）
- 段階13（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）で `floor(ndigits)` / `ceil(ndigits)`（CRuby の `rb_float_floor` / `rb_float_ceil`。floor は `x * 10^n` の丸めの誤差を上に直し、
  ceil は直さない）を足した。23 以上の桁数（`10^n` が倍精度で正確でない。判定でそのまま / `0.0` になるものを除く）、Spinel モードの負の桁数
  （Spinel は `round(n)` と同じく倍精度で計算する）、`-n > 400` は対象外。正の桁数は Spinel も同じ式で、`-0.0` もそのまま（`round(n)` と違う）。
  テストプログラム: `float_floor_ceil_digits.rb`、`float_floor_ceil_domain.rb`、`float_floor_ceil_neg_digits.rb`（known-diff）と目標プログラム `floor_ceil.rb`
- **CRuby と Spinel の差（段階9）**: `%` の符号の合わせ方（積 `y * mod` がアンダーフローすると CRuby は合わせない。意味論はモードごとに合わせる）、
  負の桁数の `round`（Spinel は倍精度で計算。`reports/2026-11-30-float-round-negative-digits.md`）、
  桁数がリテラルの `round(n)` の `-0.0`（Spinel は `0.0`。`reports/2026-11-30-float-round-literal-digits-negative-zero.md`）、
  型が決まらない値（poly）の `round(n)` の補正なし（`reports/2026-11-30-float-round-poly-receiver.md`）
- **CRuby と Spinel の差**: int64 に収まらない `to_i`・`floor`・`ceil`・`round` は CRuby が多倍長、Spinel が `RangeError`。意味論はモードごとに合わせる
- テストプログラム: `float_basic.rb`、`float_special.rb`、`float_domain_error.rb`、`float_type_error.rb`、`float_compare_error.rb`、`float_to_i_big.rb` と
  目標プログラム `newton_sqrt.rb`、`stats.rb`

## 意味論の `&&`・`||`・`!`・`case/when`（docs/decisions/2026-12-01-logic-case.md）

- `&&`・`||`（`and`・`or`）は短絡評価で、値は Ruby と同じく片方の値そのもの。`!`（`not`）は truthy の否定。`!` はクラスで定義できない
- `case/when` のパターンは Integer と String のリテラルだけ（`===` が `==` と同じ）。主語は1回だけ評価し、パターンは上から左から照合する
- 複合代入（`+= -= *= /= %=`・`||=`・`&&=`）は意味論に形を足さず、`harness/ast.rb` が読み替える（下の信頼する基盤を参照）
- テストプログラム: `logic_ops.rb`、`case_when.rb`、`op_assign.rb`、`op_assign_overflow.rb`、`case_big_pattern.rb` と目標プログラム `calendar.rb`。
  ランダム差分テストも `&&`・`||`・`!`・`case/when`・`op=` を作る（2026-12-01 にシード 10・11 の 800 本で新しい分類なし）

段階17（2026-12-01、`docs/decisions/2026-12-01-hash.md`）で `Expr` に `hash`、`HeapObj` に `hash`（組・既定値・each の数）を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` は `hashEntryBlk_congr` / `hashEachO_congr` などを足して枝を延ばしただけ）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（Hash のリテラル・`Hash.new`・Hash へのメソッド呼び出し）と、ブロックの引数の数の判定
（`blockO`。引数が2つのブロックに値を2つ渡す形を足した）だけ。凍結していない補題 `dispatch_ref`（`HeapLemmas.lean`）に、クラス名が "Hash" でない前提を
自動で示す既定の引数として足した（呼び出し側は変えていない）。

## 意味論の Hash（docs/decisions/2026-12-01-hash.md）

- キーは Integer と String だけ（段階38 で Symbol、段階78 で nil・true・false、段階79 で NaN でも -0.0 でもない Float、段階89 で -0.0 と NaN を足した。ほかのキーは意味論の対象外）。キーは `eql?` で比べる（段階89 から -0.0 と 0.0 は同じキーで、表に残るのは先に入れたほう。NaN は CRuby では同一性で比べるので、表にもう NaN のキーがあるときに NaN で探す・足すこと、リテラルの2つ目の NaN、両辺に NaN のキーがある `==`、両辺に NaN がある `Array#-` は対象外）。組は挿入順、既存のキーへの代入は位置を変えない。リテラルは既定値・k1・v1・k2・v2 の順に評価し、リテラルの既定値は nil
- `[]`・`[]=`・`size`・`length`・`empty?`・`key?`・`has_key?`・`include?`・`member?`・`fetch`（キーがなければ `KeyError`）・`fetch(k, d)`・`delete`・`keys`・`values`・`each`・`each_pair`
- `each` の数（Ruby の `iter_lev`）を Hash に持たせ、`each` の間に新しいキーを足すと `RuntimeError`（CRuby と Spinel で確認）。`each` の中の `delete` は意味論の対象外
- **意味論の対象外**: 違う Hash どうしの `==`、Hash を左に置く演算子、`puts h`・式展開、Enumerable のメソッド（`map`・`select` など）
- テストプログラム: `hash_basic.rb`、`hash_fetch_missing.rb`、`hash_add_in_each.rb`、`hash_misc.rb`、`hash_each_return.rb`、`hash_fetch_nilable_default.rb`（`spinel-bug`）と目標プログラム `tally.rb`。
  ランダム差分テストも Integer のキーの Hash のリテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` を作る

## 意味論の組み込みのクラスを開く形と継承（docs/decisions/2026-12-02-open-class-inherit.md）

- Integer・Float・String を開いて `def` を足せる。意味論が組み込みとして扱うメソッドの名前（`builtinMethodNames`）と Ruby が暗黙に呼ぶ名前は足せない。
  組み込みでない名前の呼び出しは、足したメソッド `Integer#f` を探す
- `class C < P`（P はファイルで前に定義したクラスか例外クラス）。メソッドはクラスを定義したときに P の表を写して探す。`super` は `P#m(self, args)` の呼び出し
- `is_a?`・`rescue` の祖先は、ヒープの印 `HeapObj.cls C P` をたどる。自前の例外クラスは本体が空のものだけ
- テストプログラム: `open_class.rb`・`inherit.rb`・`inherit_exc.rb`・`inherit_heap.rb`・`int_gcd_open.rb`

## 意味論の既定引数・is_a?・raise・rescue・ensure（docs/decisions/2026-12-02-raise-rescue-defaults.md）

- `raise "m"` は RuntimeError、`raise C` はメッセージがクラス名、`raise C, m`・`raise C.new(m)`、`raise e` は投げ直し、ほかの値は TypeError。C は組み込みの例外クラス 15 個
- `rescue` は上から、例外のクラスの祖先（`excParent`）に節のクラスが入る最初の節。クラスなしと `x rescue y` は StandardError。`ensure` は fuel 切れと意味論の対象外のほかは必ず実行する
- 例外で呼び出し・ブロック・proc を抜けるとき、呼び出した側の変数とフレームに戻す
- 既定引数は呼び出したメソッドの中で左から代入する。引数の数のエラーは `expected 1..2` の形
- `is_a?` の祖先は CRuby 4.0 の `ancestors` に合わせた
- **意味論の対象外**: Spinel モードで整数のオーバーフローの RangeError を rescue したとき、proc の `break`・`return` が LocalJumpError を捕まえる rescue を通り抜けるとき、
  String でないメッセージの `raise C, m`、例外の `inspect`（`p e`）
- テストプログラム: `default_args.rb`・`raise_rescue.rb`・`rescue_control.rb`・`rescue_class.rb`・`is_a.rb`・`raise_uncaught.rb`・`rescue_overflow.rb`（lean-out-of-model: spinel）・
  `spinel_bug_rescue_ivar.rb`（spinel-bug）、目標プログラム `int_gcd.rb`。ランダム差分テストは `harness/fuzz.rb --l1`

## 意味論の Symbol・定数・多重代入（docs/decisions/2026-12-02-symbol-const-masgn.md）

- Symbol: `==`・`!=` は名前の一致、`to_s`・`to_sym`・`inspect`・`length`・`size`、String の `to_sym`、`when :a`、Hash のキー（表示は `{a: 1}`、`=` で終わる名前は `{"c=": 1}`）。
  大小の比較は意味論の対象外、ほかの二項演算子は NoMethodError
- 定数: トップレベルの `X = e` をヒープの末尾に置き、メソッドの中からも読める。代入する前に読むと NameError。再代入は意味論の対象外
- 多重代入: 右辺を左から評価し、左辺に左から代入する。右辺が配列1つなら要素を配る。足りない左辺は nil。式の値は nil（値を使う位置は `harness/ast.rb` が読まない）
- テストプログラム: `symbol_basic.rb`・`symbol_hash.rb`・`symbol_nomethod.rb`（spinel-refuses）・`const_basic.rb`・`const_before_def.rb`・`masgn_basic.rb`、目標プログラム `light_fib.rb`。
  ランダム差分テストは `harness/fuzz.rb --l1`

## 意味論のブロックつきの upto・downto・each_char・each_slice（docs/decisions/2026-12-02-block-builtins.md）

- `n.upto(m) { |i| ... }`・`n.downto(m) { |i| ... }`: 終わり `m` は呼び出しのときに一度だけ決まる。受け手 `n` を返す（`break v` なら v）
- `s.each_char { |c| ... }`: 1文字の String を順に渡し、受け手を返す（意味論の String はいつも ASCII）
- `ary.each_slice(k) { |sl| ... }`: i 回目の直前のいまの配列の `i * k` 番目から k 個の新しい配列を渡し、受け手を返す（Ruby 3.1 から）。k が正でなければ ArgumentError `invalid slice size`
- **意味論の対象外**: Integer でない終わりの `upto`・`downto`、Range・Hash の `each_slice`、ブロックなしの呼び出し（Enumerator）
- テストプログラム: `block_builtins.rb`・`block_builtins_slice_zero.rb`・`block_builtins_slice_negative.rb`・`spinel_bug_upto_limit.rb`（spinel-bug）、目標プログラム `block_tools.rb`

## 意味論のよく使う組み込みメソッド（docs/decisions/2026-12-01-common-builtins.md）

- Integer: `even?`・`odd?`・`zero?`・`abs`（Spinel モードであふれると RangeError）・`chr`（印字できる ASCII と名前のある制御文字は1文字の String、0〜255 の外は RangeError）
- String: `reverse`・`upcase`・`downcase`（ASCII だけ）・`empty?`・`include?(String)`・`ord`（空なら ArgumentError）・`* n`（負なら ArgumentError）、
  配列を作る `split`（引数なしか `" "` は空白で、`""` は1文字ずつ、ほかは区切りの文字列で分け、末尾の空の部分を除く）・`chars`
- Array: `<<`（`push` と同じ）・`first`・`last`（空なら nil）・`empty?`・`include?`（`count(x)` と同じ比べ方）・`reverse`（新しい配列）・`join`・`join(String)`
- **意味論の対象外**: 名前のない制御文字（0〜6・14〜26・28〜31・127）と 128〜255 の `chr`（CRuby の `0.chr.inspect` は `"\x00"`、Spinel は `"\u0000"`）、
  オブジェクト（入れ子の配列など）を要素に持つ配列の `join`、Float を含む配列の `include?`、`split` の回数の上限と正規表現、結果が 2^30 文字を超える `*`、String の `<<`
- テストプログラム: `builtins_array.rb`・`builtins_string.rb`・`builtins_int.rb`・`builtins_ord_empty.rb`・`builtins_chr_range.rb`・`builtins_chr_negative.rb`・
  `builtins_abs_overflow.rb`（known-diff）・`builtins_str_mul_negative.rb`、目標プログラム `word_tools.rb`

## 意味論の p（docs/decisions/2026-12-01-p.md）

- `p(a, ...)`: 引数を左から評価し、それぞれの `inspect`（段階21 の `inspectTop?`）を1行ずつ出す。値は、引数なしなら nil、1つならその値（同じ参照）、2つ以上なら引数を並べた新しい配列（`pO`）
- **意味論の対象外**: `inspect` が定まらない値（値オブジェクト・Proc・ASCII でない文字を含む String、それらを含む配列・Hash）の `p`。何も出さずに対象外になる。`pp` は対象外のまま（`print` は段階49 で入った）
- テストプログラム: `p_basic.rb`、`p_raise.rb`、目標プログラム `p_trace.rb`。`tests/spinelean/p_object.rb` は `bin/spinelean check` が値オブジェクトの `p` を対象外として行つきで知らせることの確認

段階21（2026-12-01、`docs/decisions/2026-12-01-show-collections.md`）でも `Expr`・`HeapObj` は変えず、配列と入れ子のコレクションの表示（`puts`・式展開・`to_s`・`inspect`）を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` は変更なしで通った。`puts`・式展開・組み込みのメソッドは、評価器と翻訳が同じ関数 `putsO`・`interpO`・`arraySendO` などを呼ぶため）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のもの）だけ。既存の補題の文面は変えていない。

## 意味論の print・format・String#%（docs/decisions/2026-12-03-format-print.md）

- `print(a, ...)`: 引数を左から評価し、それぞれの `to_s`（式展開と同じ。配列と Hash は `inspect`）を改行なしでつなげて書く。値は nil（`printO`）。`printf(fmt, ...)` は `print(format(fmt, ...))`
- `format(fmt, a, ...)`・`sprintf`・`fmt % v`（`v` が配列のリテラルなら要素を引数に）: 指示子 `%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%`、フラグ `-`・`0`・`+`・空白、幅、精度（`formatE`）。
  `%d` に Float を渡すと 0 の方へ切り捨て、nil は TypeError、引数が足りなければ ArgumentError。余った引数は使わない
- `%f` の数字は CRuby の `BSD__dtoa` のモード3（桁が 14 以下なら倍精度の近道で作り、余りが 1/2 から誤差の幅の中なら偶数に寄せる。`format("%.2f", 2.675)` は 2.68）。
  Spinel も同じ手順を写している（`sp_float_round_ruby`）
- **意味論の対象外**: `%e`・`%g`・`%c`・`%p`・`#` フラグ・`*`・`%<name>`・`%{name}`・`1$`、負の数を符号のフラグなしで `%x`・`%o`・`%b` に出す形、`%d` に文字列、
  `%f` に文字列・無限大・NaN、非正規化数を 300 桁以上で出す `%f`、`%s` にオブジェクト、`String#%` に配列の変数（リテラルでない配列）、値オブジェクトの `print`
- テストプログラム: `format_print.rb`（定理の対象）、`format_too_few.rb`、`format_nil_int.rb`。ランダムな差分テスト `harness/format_check.rb`（`make check` は固定シードの 600 行。
  作ったときにシード 1〜26 の 4 万行以上で一致を確かめた）

## 意味論の配列と入れ子のコレクションの表示（docs/decisions/2026-12-01-show-collections.md）

- 配列の `to_s`・`inspect`・式展開: `[e1, e2]`（`inspectV?`）。要素の配列・Hash も入れ子で表示し、表示している途中の配列・Hash がまた出てきたら `[...]`・`{...}`（CRuby の `rb_exec_recursive`）。
  Hash の `to_s`・`inspect`・`puts`・式展開も、値に配列・Hash を持てるようになった
- 配列の `puts`: 要素ごとに1行（入れ子の配列は平らにする。空の配列は何も出さない。`nil` は空の行。Hash の要素は `inspect` の1行。自分を含む配列は `[...]` の1行。`putsLinesV?`）
- Integer・Float・String・nil・true・false・Range の `inspect` と、nil・true・false・String・Range の `to_s`
- **意味論の対象外**: 値オブジェクト・Proc を要素に持つ配列・Hash の表示（CRuby はアドレスを含む）、ASCII でない文字を含む String の `inspect`、`p`・`print`・`pp`（`p` は段階29 で足した）
- テストプログラム: `show_basic.rb`、`show_recursive.rb`、Spinel のバグの再現 `spinel_bug_puts_recursive_array.rb`（`# spinel-bug:`）と目標プログラム `show_table.rb`

段階20（2026-12-01、`docs/decisions/2026-12-01-each-with-index.md`）でも `Expr`・`HeapObj` は変えず、組み込みのメソッドと、`puts`・式展開の Hash の表示を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` の `blockSendO_congr` / `_eventually` の場合分けに1行ずつ足した）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のもの）だけ。既存の補題の文面は変えていない。

## 意味論の each_with_index・Hash の表示・Float の sum（docs/decisions/2026-12-01-each-with-index.md）

- 配列・Range の `each_with_index { |x, i| ... }`: 要素と添字の2つをブロックに渡し、レシーバを返す（`eachIdxO`。配列は `each` と同じく毎回いまの長さを読む）。`break`・`next`・`return` はほかのブロックと同じ
- Hash の `puts h`・`"#{h}"`・`h.to_s`: `{k => v, ...}`（CRuby 3.4 からの形。段階20 の `hashInspect?` は段階21 で入れ子も表示する `inspectV?` に置き換えた）。値は Integer・true・false・nil・String・Float・Range だけ。String の `inspect` は ASCII だけ（`"`・`\`・`#{`・`#$`・`#@` の前に `\`、名前のある制御文字は `\n` など、ほかの制御文字は `\u00XX`）
- Float を含む `sum`: Integer を正確に足した後、最初の Float から先を Kahan-Babuska の補正つきで足す（`kbStep`・`kbLoop`。CRuby の `rb_ary_sum` と `sum_iter_Kahan_Babuska`）。
  初期値が Float の `Array#sum(0.0)` は CRuby では補正なしの `+`（`plainFloatSum`）、Range・Hash の `sum(0.0) { }` は補正つき
- **意味論の対象外**: 引数が1つのブロックの `each_with_index`、Hash の `each_with_index`、`each.with_index` などの Enumerator、
  配列・Hash・値オブジェクトを値に持つ Hash の表示、ASCII でない文字を含む String の表示（CRuby ではロケールで変わる）、配列の `puts`、
  Spinel モードの `Array#sum(0.0)`（`spinel-array-sum-float-init`）、ブロックなしの `Range#sum(0.0)`、Integer と Float 以外を含む `sum`
- テストプログラム: `each_with_index.rb`、`each_with_index_error.rb`、`hash_puts.rb`、`float_sum.rb`、`float_sum_init.rb`（`known-diff`）、`float_sum_overflow.rb`（`known-diff`）と目標プログラム `index_stats.rb`

## 意味論の count・min・max・sort・inject（docs/decisions/2026-12-01-count-sort-inject.md）

- 配列: `count`・`count(x)`・`count { }`・`min`・`max`・`sort`（`min`・`max`・`sort` は要素がすべて Integer のとき）・`inject`・`reduce`（初期値あり・なし）。
  Range: `count`・`count { }`・`min`・`max`・`inject`・`reduce`。Hash: `count`・`count { |k, v| }`
- `count(x)` は要素ごとに `e == x` を左から評価する。`inject` は CRuby の `inject_i` と同じく途中の値を持ち、空で初期値がなければ nil。`sort` は挿入ソート
- **意味論の対象外**: Integer 以外を含む配列の `min`・`max`・`sort`、ブロックつきの `sort`・`min`・`max` と `sort_by` など、`count(x)` の Float の比較、
  Hash の `inject`・`min`・`max`・`sort`、Symbol の `inject(:+)`、引数が1つのブロックの `inject`、Spinel モードで int64 に収まらない `Range#count`
- テストプログラム: `enum_fold.rb`、`enum_fold_ctl.rb`、`enum_fold_errors.rb` と目標プログラム `fold_stats.rb`、Spinel のバグの再現 `empty_range_inject.rb`（`# spinel-bug:`）

## 意味論の map・select・reject・sum（docs/decisions/2026-12-01-map-select-sum.md）

- 配列・Range: `select`・`filter`・`reject`・`sum`・`sum(s)`（ブロックあり・なし）。Hash: `map`・`select`・`filter`・`reject`（既定値 nil の新しい Hash）・`sum { |k, v| }`・`sum(s) { |k, v| }`
- `sum` は Integer だけを左から1つずつ足す（Spinel モードは途中のあふれで RangeError）。ブロックつきの `sum` が Spinel モードであふれる場合と、`Range#sum` が Spinel モードであふれる・要素が 2^30 個を超える場合は意味論の対象外
- 配列の `select` はブロックの後の要素を、`reject` はブロックに渡した要素を残す。Hash の `select`・`reject` は Hash の写しを回す。Hash の `map`・`sum` は `each` と同じく回している間の新しいキーで RuntimeError
- **意味論の対象外**: Float・String・nil の `sum`、ブロックなしの Hash の `sum`、`count`・`min`・`max`・`sort` など、配列の要素を分解するブロックの引数
- テストプログラム: `enum_basic.rb`、`enum_mutation.rb`、`sum_overflow.rb`、`sum_block_overflow.rb`、`range_sum_overflow.rb` と目標プログラム `enum_stats.rb`、
  Spinel のバグの再現 `enum_capture_spinel.rb`・`hash_map_add_key.rb`・`range_sum_huge.rb`・`hash_fetch_default_lazy.rb`・`empty_hash_literal_key.rb`（`# spinel-bug:`）

## 意味論の Range・範囲のパターン・until（docs/decisions/2026-12-01-range-until.md）

- Range は両端が Integer のものだけ（`Value.range`。ヒープに置かない不変の値）。`include?`・`member?`・`cover?`・`===`・`first`・`last`・`each`・`map`、`puts` と式展開（`1..5`）、`==`（両端と `...` かどうかで比べる）
- `include?` などに Float を渡すと正確に比べ、数でない値は false（CRuby と Spinel で確認）。ユーザー定義のクラスのオブジェクトは意味論の対象外
- `case` のパターンに Integer のリテラルを両端にした範囲（`pat === v` は `cover?`）
- `until c ... end`・`b until c` は `harness/ast.rb` が `while !c` に読み替える（下の信頼する基盤を参照）。修飾子の if・unless・while は段階1から Prism が同じノードにするので読めていた
- テストプログラム: `range_basic.rb`、`range_cover.rb`、`range_int64_edge.rb`、`case_range.rb`、`case_range_big_pattern.rb`、`until_modifier.rb` と目標プログラム `grades.rb`。
  ランダム差分テストも範囲のパターン・`(lo..hi).include?(e)`・両端が式の `(a..b).each` を作る

## 意味論の return（docs/decisions/2026-12-01-return.md）

- メソッドの本体（トップレベルのメソッドとクラスのインスタンスメソッド。ブロックを受け取るメソッド自身の本体を含む）の `return` / `return e`。
  if・case・while・until・組み込みのブロック（`each`・`map`・`times`、Range の `each`・`map`）の中からも、いまのメソッドを抜ける。lambda の本体の `return` は lambda の値
- **意味論の対象外**: `yield` で呼ばれるブロックの中の `return`（Ruby ではブロックを書いたメソッドから戻る）と、proc の本体の `return`（評価器の `noRetO`）
- **読まないもの**（`harness/ast.rb` が `Unsupported`）: トップレベルの `return`（CRuby ではプログラムを終える）、`initialize` の中の `return`（`new` の値は変わらない）、値が2つ以上の `return`
- **CRuby と Spinel で一致を確かめたこと**（2026-12-01）: 上の形すべてと、`yield` で呼ばれるブロックの `return`・トップレベルの `return`・`initialize` の `return`（読まない形も含む）
- テストプログラム: `return_basic.rb`、`return_overflow.rb`（`known-diff`）と目標プログラム `early_return.rb`。ランダム差分テストもメソッドの本体に `return (e) if c` を作る

## 意味論のブロックなしの step（ArithmeticSequence。docs/decisions/2026-12-04-arith-seq.md）

- Integer・Float の `step(limit, step = 1)`・Range の `step(s)`・`(Range のリテラル) % s` をブロックなしで呼ぶと、内部の配列
  `[元のレシーバ, 始まり, 終わり, 幅, 端を含まないか]` の `%aseq_y` を覚えた Enumerator を作る。幅が 0 なら作るときに ArgumentError
- `begin`・`end`・`step`・`exclude_end?`・`size`・引数なしの `first`・`last`・`last(n)`・`==` は CRuby の `arith_seq_*` を写した。
  `each` は自分を返す。ほかは Enumerator のメソッド（値は段階45・47 のブロックつきの `step` と同じ列）
- **意味論の対象外**: 数でない終わりや幅、NaN の幅、Float が絡む `last`、ほかの Enumerator の `size`・`begin` など（段階84 までは終わりのない列とキーワード引数も）
- Range の `begin`・`end`・`exclude_end?` も足した
- テストプログラム: `arith_seq.rb`、`spinel_bug_arith_seq_array.rb`（`spinel-bug`）。ランダム差分テストは `harness/arith_seq_check.rb`

## 意味論の終わりのない step とキーワード引数の step（段階84。docs/decisions/2026-12-04-endless-step.md）

- ブロックつきの数の `step` は `numStepO`（CRuby の `num_step`）。終わりが nil（`b.step { }`・`b.step(nil, s) { }`）なら終わりがない。
  始まりと幅が Integer なら `a + i * s` を渡し続け、Float が絡めば終わりを幅の向きの ±無限大にした `ruby_float_step`。終わりが幅の向きの
  Float の無限大で始まりと幅が Integer のときも Integer を渡す。幅が 0 なら ArgumentError
- ブロックなしの終わりのない `step` は終わりが nil の ArithmeticSequence。`size` は Infinity、引数なしの `first` は始まり、`last` は RangeError
- キーワード引数の `step`（`to:`・`by:`）は位置の引数の `step(終わり, 幅)` と同じ。`to:` がなければ終わりは nil、`by:` がないか nil なら幅は 1
- **意味論の対象外**: Fixnum の範囲（±2^62）を越える値を渡す終わりのない Integer の `step`（CRuby は C の long で足して値が壊れる）、
  始まりか幅が Fixnum でない終わりのない列（CRuby は Float で回す）、終わりのない Range
- **spinelean の Ruby の外**（`harness/ast.rb`）: `to:`・`by:` 以外のキー、`x.step(e, to: m)` など CRuby が ArgumentError にする形、
  `step` という名前のメソッドを定義したプログラムのキーワード引数の `step`
- テストプログラム: `endless_step.rb`、`spinel_bug_step_by_only.rb`・`spinel_bug_step_float_inf_limit.rb`・
  `spinel_bug_float_step_endless_block.rb`（`spinel-bug`）。ランダム差分テストは `harness/arith_seq_check.rb` の kw_endless


## 意味論のブロックが例外で抜けたときの呼び出し元の変数（段階92。docs/decisions/2026-12-05-uniq-receiver-mut.md）

- ブロックが例外を起こしたとき、それまでにブロックが書き換えた呼び出し元の変数（`frames`）を残す。段階91 までは入ったときのものに戻していたので、
  Enumerable の本体（`group_by`・`find`・`min_by`・`uniq` など）や `@xs.each { |x| yield x }` の形の `each` に渡したブロックの書き換えが消えていた
- Hash の `uniq`（`each`）はブロックが書き換えたまだ読んでいない組の値を読む。`each` の間に新しいキーを足すと RuntimeError（段階17 から）
- **意味論の対象外**（変わらない）: `each` の間の Hash#delete
- テストプログラム: `uniq_receiver_mut.rb`（`spinel-bug`、reports/2026-12-05-enum-uniq-reads-first.md）、`block_exc_outer_vars.rb`

## make coverage で見つけた食い違いの修正（2026-12-05。docs/decisions/2026-12-05-coverage-mismatches.md）

- クラスのメソッドと initialize の既定引数（`ClassMember.toMethod` が既定値を捨てていた）、引数なしの `Data#with`（受け手そのもの）、
  `String#-@`（同じ文字列）、`Range#cover?` に Integer の Range を渡す形（`rangeCoverRange`）
- **意味論の対象外**: `zip` に意味論が受け取れる数（3 つ）より多い引数を渡す形（`variadicArityTag`。これまでは ArgumentError）
- **spinelean の Ruby の外**（`harness/ast.rb`）: ブロックを使う上のメソッドへの `super`（意味論の `super` はブロックを渡さない）、
  このファイルで定義していない組み込みのクラス・モジュールの `new`、トップレベルで代入していない定数の参照（モジュールの本体で代入した同じ名前の定数があっても）
- テストプログラム: `coverage_fixes.rb`
