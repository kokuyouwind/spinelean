# 意味論の段階ごとの範囲

[信頼の境界](../trust-boundary.md) の「テスト済み」の続き。段階ごとの意味論の範囲、対象外とした項目、検証に使うテストプログラムをまとめる。

> この記録は段階115で閉じた（docs/decisions/2026-12-06-conflict-free-layout.md）。以後の変更は [changes/](changes/) に1変更1ファイルで書く。このファイルは `make check` の `layout-check` が変更を止める。

## 意味論の Integer（docs/decisions/2026-11-29-minimal-subset.md）

- CRuby モード: 多倍長整数（Lean の `Int`）
- Spinel モード: 符号付き64bit。`+ - * / %` と単項 `-` の結果が範囲外なら `RangeError`。`/` `%` は両モードとも床除算
- Spinel モードでの対象外: int64 を超える整数リテラル（Spinel は Bignum にする）。評価器は `outOfModel` を返す
- Spinel の「増えるローカル変数の自動 Bignum 昇格」も意味論の対象外（docs/decisions/2026-11-30-while.md）。Spinel モードで `while` を含むプログラムが整数オーバーフロー（`RangeError`）を起こしたら `outOfModel` にする（`spinelPromotion`）。どの変数が昇格するかは Spinel の静的解析次第なので、意味論では再現しない。`while` を含まないプログラムでは昇格が起きないことを確認しているが、証明やテストで保証しているわけではない

## 意味論の String（docs/decisions/2026-11-30-string.md）

- 不変で ASCII のみ。非 ASCII の文字列リテラルは `ast.rb` が読まず、意味論も `outOfModel`
- 対応したのはリテラル、式展開、`+`（連結）、`==` / `!=`、`length`、`[]`（Integer 1つ）、`Integer#to_s`、`String#to_i`（10進）。Ruby にあっても範囲外の組み合わせ（`String#*`、比較、`nil.to_s`、`s[i, n]` など）は `outOfModel`
- `puts` は改行で終わる文字列には改行を追加しない（`Value.putsLine`）
- `String#to_i` の Spinel モード対象外: `0d` / `0D` の接頭辞（CRuby は10進接頭辞として読み、Spinel は 0 にする）。int64 を超える値は Spinel と同じく Spinel モードで `RangeError`
- テストプログラム: `string_basic.rb`、`string_to_i.rb`、`string_type_error.rb`、`string_int_type_error.rb`、`string_nil_index.rb` と目標プログラム `fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb`

## 意味論の値オブジェクト（docs/decisions/2026-11-30-value-object.md）

- ヒープも同一性も持たない値 `Value.obj`。継承・再オープン・入れ子クラス・予約メソッド名・組み込みクラス名は扱わない
- インスタンス変数への代入は initialize 内のみ。initialize 内の `self`、オブジェクト同士の `==`、オブジェクトの `puts` / 式展開、クラスに未定義のメソッド呼び出しは `outOfModel`
- Spinel モードでの対象外: 定義より前の `C.new`（Spinel はコンパイル時にクラスを解決するため NameError にならない）
- テストプログラム: `object_basic.rb`、`object_arity.rb`、`object_overflow.rb`、`object_undefined_class.rb` と目標プログラム `fraction.rb`、`linked_list.rb`

## 意味論のヒープ・Array・ブロック（docs/decisions/2026-11-30-heap-array-block.md）

- ヒープは番地の列（解放しない）。`attr_writer` / `attr_accessor` があるクラスか、initialize の外でインスタンス変数に代入するクラスだけをヒープに置き、ほかは段階3の値オブジェクトのまま扱う
- Array は `size`・`length`・`[]`・`[]=`・`push`・`pop` のみ。異なる配列同士の `==`（要素で比較）と他のメソッドは `outOfModel`（段階75 で、異なる配列同士の `==` を要素比較に対応させた。両方が NaN の Float や、Comparable を include したクラスのオブジェクトを比較する組み合わせだけ `outOfModel`。`docs/decisions/2026-12-03-array-eq.md`、テストプログラム `array_eq.rb`。段階76 で、異なる Hash 同士の `==` もエントリ比較に対応させた。`docs/decisions/2026-12-03-hash-eq.md`、テストプログラム `hash_eq.rb`）
- 段階77 で、`index`（`find_index` と同じ本体）、`delete`（ブロックなしは `rb_ary_delete` と同じく `e == x` で比較し、Float を含む比較は `outOfModel`。ブロック付きは見つからないときだけブロックを呼ぶ）、ブロック付き `uniq`（要素が1つ以下ならブロックを呼ばずにコピー）、配列同士の `-`（要素がすべて Integer・String・Symbol・nil・true・false のときのみ。ほかは `outOfModel`）を追加した。`docs/decisions/2026-12-03-array-index-delete-uniq.md`、テストプログラム `array_index_delete.rb`（段階90: ブロック付き `uniq` も `each` と同じく毎回現在の長さと `i` 番目を読み直す（CRuby の `ary_add_hash_by`）。意味論は段階46 からそうなっていたことを `uniq_mutating.rb` で確かめた。`docs/decisions/2026-12-05-uniq-mutating-block.md`）（段階91: Range・Hash・`include Enumerable` の `uniq` は Enumerable#uniq 本体が `each` でブロックを呼ぶため、要素が1つ以下でもブロックを呼ぶ（Array#uniq と異なる）。状態を変えるブロックでも CRuby・Spinel と一致することを `uniq_range_hash.rb` で確かめた。意味論は変更していない。`docs/decisions/2026-12-05-uniq-range-hash-enum.md`）
- ブロックは `each`・`map`・`times` に渡す、外へ持ち出さないものだけ。引数は 0 個または 1 個
- テストプログラム: `array_basic.rb`、`array_index_error.rb`、`block_basic.rb`、`object_mutable.rb` と目標プログラム `binary_search.rb`、`insertion_sort.rb`、`stack.rb`

## 意味論の yield（docs/decisions/2026-11-30-yield.md）

- ユーザー定義クラスのメソッドへ、外に出ないブロックを渡せる（`yield` で呼ぶ）。`block_given?`・`&blk`・`proc` / `lambda`・`next` / `break` は読み込まない
- ブロックなしで呼んだメソッドの `yield` は LocalJumpError。`yield` に配列を1つ渡し、ブロック引数が2つ以上なら分解する（CRuby・Spinel とも確認済み）
- spinelean の Ruby の外: ブロックを使って自分を再帰呼び出しするメソッド。Spinel はコンパイルしない（制約でありバグではない）が、意味論は検出せず CRuby と同じ結果を返す
- テストプログラム: `yield_basic.rb`、`yield_no_block.rb`、`yield_splat.rb`、`yield_heap.rb`、`yield_recursive.rb`（`spinel-refuses`）と目標プログラム `bag.rb`

## 意味論の block_given?・next・break（docs/decisions/2026-11-30-block-control.md）

- `block_given?`、ブロック（組み込み・`yield` で呼ぶもの）と while 内の `next` / `break`（値は 0 個または 1 個）、トップレベル `def` へのブロック付き呼び出し。`next` / `break` をブロックと while の外に書くと `harness/ast.rb` が `Unsupported` にする。`&blk`・`proc` / `lambda`・`return`・`redo` は読み込まない（`&blk`・Proc は段階8、`return` は段階12で追加）
- CRuby と Spinel で一致を確かめた項目（2026-11-30）: `each`・`map`・`times`・while の `next` / `break`（値付き含む）、`yield` で呼ばれたブロックの `break` が「そのブロックを書いた呼び出し」だけを終了すること（入れ子含む）、`block_given?`、トップレベルメソッドの `yield` とブロックなしの LocalJumpError
- 段階5との違い: ブロックを使って自分を再帰呼び出しする**トップレベルの**メソッドは Spinel もコンパイルする（コンパイルしないのはクラスメソッドだけ）
- `yield` で呼ばれたブロックの `break` の飛び先は `frames` の長さで決める（意味論の設計。差分テストで確かめた）
- テストプログラム: `block_control.rb`、`block_nested_break.rb`、`block_given_top.rb` と目標プログラム `search_break.rb`

## 意味論の Proc（docs/decisions/2026-11-30-proc.md）

- `proc { }`・`lambda { }`・`Proc.new { }`・`->(x) { }`、`p.call(...)`、`def m(&blk)`、`m(args) { ... }`（`m` が `&blk` を受け取るとき）、`m(args, &p)`。Proc 本体が参照する外側変数は、Proc 生成時点でヒープのセルへ移す（キャプチャされる変数は `harness/ast.rb` が Prism の depth から決める）
- CRuby と Spinel で一致を確かめた項目（2026-11-30）: 変数を参照でキャプチャすること（生成後の代入も見える、2つの Proc が同じ変数を共有する、メソッドから返した Proc がメソッドの変数を保持し続ける、`times` のブロック引数は回ごとに別の変数になる、while 内の変数は1つ）、proc 引数数の緩さと配列1つの分解、lambda 引数数の ArgumentError、`next` で Proc の値を返す挙動、lambda の `break`、`&blk` の受け渡し、インスタンス変数を読み書きする Proc
- 意味論の対象外: 段階8〜13 は proc の `break`（CRuby・Spinel とも LocalJumpError か、`&blk` で渡したブロックなら呼び出しから抜ける）。段階14（`docs/decisions/2026-12-01-block-return.md`）から、`&blk` に書いたブロックの `break` はその呼び出しの値、受け止められない `break` は LocalJumpError、`&blk` に書いたブロックの `return` は呼び出し元のメソッドから戻る（トップレベルならプログラム終了）。段階16（`docs/decisions/2026-12-01-proc-return-home.md`）から、`proc { }` で作った Proc の `return` も、作成したメソッド（または lambda）が実行中ならそこから戻り、終了していれば LocalJumpError、トップレベルで作ったものはプログラムを終了する（呼び出しの印で判定）。Spinel モードでは、本体に `return` を含む proc を作成した Proc（`&blk` に渡すブロックを含む）の呼び出しを対象外とする（Spinel は proc・lambda 本体内で作った proc の `return` をその proc から戻るだけにする。`reports/2026-12-01-nested-proc-return.md`）。ほか、`nil.call`、Proc の `call` 以外のメソッド、組み込みメソッド（`each` など）への `&p` 渡し、値オブジェクトの initialize 内での Proc 生成
- 読み込まない構文（`harness/ast.rb` が `Unsupported`）: Proc 本体内の `yield` と `block_given?`、`&blk` を受け取るメソッド内の `yield` と `block_given?`、無名の `&`
- CRuby と Spinel の差: Proc / lambda 本体内の `block_given?` は、CRuby では外側メソッドのブロック有無を返し、Spinel では常に false を返す（`reports/2026-11-30-block-given-in-proc.md`。spinelean の Ruby は読み込まないため、テストプログラムには含めていない）
- テストプログラム: `proc_basic.rb`、`proc_lambda_arity.rb`、`proc_object.rb` と目標プログラム `closure_counter.rb`。段階13からランダム差分テストでも Proc を生成する（`docs/decisions/2026-12-01-fuzz-proc-float-floor.md`）

## 意味論の Float（docs/decisions/2026-11-30-float.md）

- 値は Lean コアの IEEE 754 binary64 論理モデル `Float.Model`（`@[extern]` を使わない定義）。両モード共通（Spinel モードでも Float はオーバーフローせず Infinity になる）
- 対応したのはリテラル（ソースの10進表記を意味論が正しく丸める）、`+ - * /`（Integer との混在可。Integer は round-to-nearest-even で Float へ変換）、比較（Integer と Float は正確に比較）、単項マイナス、`Integer#to_f`、`Float#to_f`・`to_s`・`to_i`・`floor`・`ceil`・`round`（引数なし）
- `Float#to_s` は自前実装（往復可能な最短の数字列と、Ruby の固定小数点 / 指数表記の切り替え）。正しさは未証明で、差分テストにより確かめる
- 段階9（docs/decisions/2026-11-30-float-mod-round.md）で `%`（CRuby の `flodivmod`。右辺が 0 なら ZeroDivisionError）と `round(ndigits)`（CRuby の `flo_round` と `round_half_up`）を追加した。Spinel モードの負の桁数、および Spinel モードで 0 以外の値が `-0.0` になる場合は対象外。`**`・`Math`・文字列との変換などは読み込まない
- 段階15（docs/decisions/2026-12-01-do-while-round15.md）で、`round` の桁数が 15 以上で有理数計算に入る場合（段階9では対象外）について、CRuby モードでは CRuby の `rb_flo_round_by_rational` の手順（有理数の四捨五入、約分した分子・分母を Fixnum / Bignum で分ける `rb_int_fdiv_double`、BDIGIT 32 ビットの `big_fdiv_int`）を写して定義した。`big2dbl` は最近接偶数丸めとして実装（bignum.c を読んで確認し、差分テストでも確かめる）。Spinel モードでは対象外（Spinel は10進文字列へ直して丸める別方式であり、CRuby と異なる値になることがある。`reports/2026-12-01-float-round-15-digits.md`）。テストプログラム: `float_round_digits15.rb`（known-diff）
- 段階13（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）で `floor(ndigits)` / `ceil(ndigits)`（CRuby の `rb_float_floor` / `rb_float_ceil`。floor は `x * 10^n` の丸め誤差を上に補正し、ceil は補正しない）を追加した。23 以上の桁数（`10^n` が倍精度で正確でない。判定でそのまま、または `0.0` になる場合を除く）、Spinel モードの負の桁数（Spinel は `round(n)` と同じく倍精度計算）、`-n > 400` は対象外。正の桁数は Spinel も同じ式で、`-0.0` もそのまま（`round(n)` と異なる）。テストプログラム: `float_floor_ceil_digits.rb`、`float_floor_ceil_domain.rb`、`float_floor_ceil_neg_digits.rb`（known-diff）と目標プログラム `floor_ceil.rb`
- CRuby と Spinel の差（段階9）: `%` の符号合わせ（積 `y * mod` がアンダーフローすると CRuby は合わせない。意味論はモードごとに合わせる）、負の桁数の `round`（Spinel は倍精度計算。`reports/2026-11-30-float-round-negative-digits.md`）、桁数がリテラルの `round(n)` における `-0.0`（Spinel は `0.0`。`reports/2026-11-30-float-round-literal-digits-negative-zero.md`）、型が定まらない値（poly）の `round(n)` で補正しない点（`reports/2026-11-30-float-round-poly-receiver.md`）
- CRuby と Spinel の差: int64 に収まらない `to_i`・`floor`・`ceil`・`round` は CRuby が多倍長、Spinel が `RangeError`。意味論はモードごとに合わせる
- テストプログラム: `float_basic.rb`、`float_special.rb`、`float_domain_error.rb`、`float_type_error.rb`、`float_compare_error.rb`、`float_to_i_big.rb` と目標プログラム `newton_sqrt.rb`、`stats.rb`

## 意味論の `&&`・`||`・`!`・`case/when`（docs/decisions/2026-12-01-logic-case.md）

- `&&`・`||`（`and`・`or`）は短絡評価で、値は Ruby と同じく評価された側の値そのもの。`!`（`not`）は truthy の否定。`!` はクラスで定義できない
- `case/when` のパターンは Integer と String のリテラルのみ（`===` が `==` と同じ）。対象式は1回だけ評価し、パターンは上から左から順に照合する
- 複合代入（`+= -= *= /= %=`・`||=`・`&&=`）は意味論へ構文を足さず、`harness/ast.rb` が読み替える（下の信頼する基盤を参照）
- テストプログラム: `logic_ops.rb`、`case_when.rb`、`op_assign.rb`、`op_assign_overflow.rb`、`case_big_pattern.rb` と目標プログラム `calendar.rb`。ランダム差分テストも `&&`・`||`・`!`・`case/when`・`op=` を生成する（2026-12-01 にシード 10・11 の 800 本で新しい分類なし）

段階17（2026-12-01、`docs/decisions/2026-12-01-hash.md`）で `Expr` に `hash`、`HeapObj` に `hash`（エントリ列・デフォルト値・each の数）を追加した。
`Correct.lean` の主張文面と凍結した主張は変えていない（`DenoteProof.lean` は `hashEntryBlk_congr` / `hashEachO_congr` などを足して分岐を延ばしただけ）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（Hash リテラル・`Hash.new`・Hash へのメソッド呼び出し）と、ブロック引数数の判定（`blockO`。引数2つのブロックに値を2つ渡す場合を追加）のみ。凍結していない補題 `dispatch_ref`（`HeapLemmas.lean`）には、クラス名が "Hash" でない前提を自動で示すデフォルト引数として追加した（呼び出し側は変更していない）。

## 意味論の Hash（docs/decisions/2026-12-01-hash.md）

- キーは Integer と String のみ（段階38 で Symbol、段階78 で nil・true・false、段階79 で NaN でも -0.0 でもない Float、段階89 で -0.0 と NaN を追加。ほかのキーは意味論の対象外）。キーは `eql?` で比較する（段階89 から -0.0 と 0.0 は同一キーとみなし、先に入れた側を表に残す。NaN は CRuby では同一性で比較するため、表にすでに NaN キーがある状態で NaN を探索・追加する操作、リテラルの2つ目の NaN、両辺に NaN キーがある `==`、両辺に NaN がある `Array#-` は対象外）。エントリは挿入順を保ち、既存キーへの代入は位置を変えない。リテラルはデフォルト値・k1・v1・k2・v2 の順に評価し、リテラルのデフォルト値は nil
- `[]`・`[]=`・`size`・`length`・`empty?`・`key?`・`has_key?`・`include?`・`member?`・`fetch`（キーがなければ `KeyError`）・`fetch(k, d)`・`delete`・`keys`・`values`・`each`・`each_pair`
- `each` の入れ子数（Ruby の `iter_lev`）を Hash に持たせ、`each` 実行中に新しいキーを追加すると `RuntimeError`（CRuby と Spinel で確認済み）。`each` 中の `delete` は意味論の対象外
- 意味論の対象外: 異なる Hash 同士の `==`、Hash を左辺に置く演算子、`puts h`・式展開、Enumerable メソッド（`map`・`select` など）
- テストプログラム: `hash_basic.rb`、`hash_fetch_missing.rb`、`hash_add_in_each.rb`、`hash_misc.rb`、`hash_each_return.rb`、`hash_fetch_nilable_default.rb`（`spinel-bug`）と目標プログラム `tally.rb`。ランダム差分テストも Integer キーの Hash リテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` を生成する

## 意味論の組み込みのクラスを開く形と継承（docs/decisions/2026-12-02-open-class-inherit.md）

- Integer・Float・String を開いて `def` を追加できる。意味論が組み込みとして扱うメソッド名（`builtinMethodNames`）と Ruby が暗黙に呼ぶ名前は追加できない。組み込み以外の名前に対する呼び出しは、追加したメソッド `Integer#f` などを探す
- `class C < P`（P はファイル内で前に定義したクラスまたは例外クラス）。メソッドはクラス定義時に P の表をコピーして探索する。`super` は `P#m(self, args)` の呼び出しになる
- `is_a?`・`rescue` の祖先判定は、ヒープ上の印 `HeapObj.cls C P` をたどる。自前の例外クラスは本体が空のものに限る
- テストプログラム: `open_class.rb`・`inherit.rb`・`inherit_exc.rb`・`inherit_heap.rb`・`int_gcd_open.rb`

## 意味論の既定引数・is_a?・raise・rescue・ensure（docs/decisions/2026-12-02-raise-rescue-defaults.md）

- `raise "m"` は RuntimeError、`raise C` はクラス名をメッセージとする例外、`raise C, m`・`raise C.new(m)`、`raise e` は再送出、その他の値は TypeError。C は組み込み例外クラス 15 個
- `rescue` は上から順に、例外クラスの祖先（`excParent`）に節のクラスが含まれる最初の節を選ぶ。クラス指定なしと `x rescue y` は StandardError を捕まえる。`ensure` は fuel 切れと意味論の対象外を除き必ず実行する
- 例外で呼び出し・ブロック・proc を抜ける際、呼び出し元の変数とフレームへ戻す
- デフォルト引数は呼び出されたメソッド内で左から順に代入する。引数数のエラーは `expected 1..2` の形式
- `is_a?` の祖先関係は CRuby 4.0 の `ancestors` に合わせた
- 意味論の対象外: Spinel モードで整数オーバーフローの RangeError を rescue した場合、proc の `break`・`return` が LocalJumpError を捕まえる rescue を通り抜ける場合、String 以外のメッセージを渡す `raise C, m`、例外の `inspect`（`p e`）
- テストプログラム: `default_args.rb`・`raise_rescue.rb`・`rescue_control.rb`・`rescue_class.rb`・`is_a.rb`・`raise_uncaught.rb`・`rescue_overflow.rb`（lean-out-of-model: spinel）・`spinel_bug_rescue_ivar.rb`（spinel-bug）、目標プログラム `int_gcd.rb`。ランダム差分テストは `harness/fuzz.rb --l1`

## 意味論の Symbol・定数・多重代入（docs/decisions/2026-12-02-symbol-const-masgn.md）

- Symbol: `==`・`!=` は名前一致、`to_s`・`to_sym`・`inspect`・`length`・`size`、String の `to_sym`、`when :a`、Hash のキー（表示は `{a: 1}`、`=` で終わる名前は `{"c=": 1}`）。大小比較は意味論の対象外、他の二項演算子は NoMethodError
- 定数: トップレベルの `X = e` をヒープ末尾に置き、メソッド内からも読める。代入前に読むと NameError。再代入は意味論の対象外
- 多重代入: 右辺を左から評価し、左辺へ左から代入する。右辺が配列1つなら要素を配る。足りない左辺は nil。式の値は nil（値を使う位置は `harness/ast.rb` が読み込まない）
- テストプログラム: `symbol_basic.rb`・`symbol_hash.rb`・`symbol_nomethod.rb`（spinel-refuses）・`const_basic.rb`・`const_before_def.rb`・`masgn_basic.rb`、目標プログラム `light_fib.rb`。ランダム差分テストは `harness/fuzz.rb --l1`

## 意味論のブロックつきの upto・downto・each_char・each_slice（docs/decisions/2026-12-02-block-builtins.md）

- `n.upto(m) { |i| ... }`・`n.downto(m) { |i| ... }`: 終了値 `m` は呼び出し時に一度だけ評価する。レシーバ `n` を返す（`break v` なら v）
- `s.each_char { |c| ... }`: 1文字の String を順に渡し、レシーバを返す（意味論の String は常に ASCII）
- `ary.each_slice(k) { |sl| ... }`: i 回目直前の配列から `i * k` 番目以降 k 個の新しい配列を作って渡し、レシーバを返す（Ruby 3.1 以降の仕様）。k が正でなければ ArgumentError `invalid slice size`
- 意味論の対象外: Integer 以外の終了値を渡す `upto`・`downto`、Range・Hash の `each_slice`、ブロックなしの呼び出し（Enumerator）
- テストプログラム: `block_builtins.rb`・`block_builtins_slice_zero.rb`・`block_builtins_slice_negative.rb`・`spinel_bug_upto_limit.rb`（spinel-bug）、目標プログラム `block_tools.rb`

## 意味論のよく使う組み込みメソッド（docs/decisions/2026-12-01-common-builtins.md）

- Integer: `even?`・`odd?`・`zero?`・`abs`（Spinel モードでオーバーフローすると RangeError）・`chr`（印字可能な ASCII と名前付き制御文字は1文字の String、0〜255 の範囲外は RangeError）
- String: `reverse`・`upcase`・`downcase`（ASCII のみ）・`empty?`・`include?(String)`・`ord`（空なら ArgumentError）・`* n`（負なら ArgumentError）、配列を返す `split`（引数なしか `" "` は空白で、`""` は1文字ずつ、ほかは区切り文字列で分割し、末尾の空要素を除く）・`chars`
- Array: `<<`（`push` と同じ）・`first`・`last`（空なら nil）・`empty?`・`include?`（`count(x)` と同じ比較）・`reverse`（新しい配列）・`join`・`join(String)`
- 意味論の対象外: 名前のない制御文字（0〜6・14〜26・28〜31・127）と 128〜255 の `chr`（CRuby の `0.chr.inspect` は `"\x00"`、Spinel は `"\u0000"`）、オブジェクト（入れ子の配列など）を要素に持つ配列の `join`、Float を含む配列の `include?`、`split` の回数上限と正規表現、結果が 2^30 文字を超える `*`、String の `<<`
- テストプログラム: `builtins_array.rb`・`builtins_string.rb`・`builtins_int.rb`・`builtins_ord_empty.rb`・`builtins_chr_range.rb`・`builtins_chr_negative.rb`・`builtins_abs_overflow.rb`（known-diff）・`builtins_str_mul_negative.rb`、目標プログラム `word_tools.rb`

## 意味論の p（docs/decisions/2026-12-01-p.md）

- `p(a, ...)`: 引数を左から評価し、各引数の `inspect`（段階21 の `inspectTop?`）を1行ずつ出力する。戻り値は引数なしなら nil、1つならその値（同じ参照）、2つ以上なら引数を並べた新しい配列（`pO`）
- 意味論の対象外: `inspect` が定まらない値（値オブジェクト・Proc・非 ASCII 文字を含む String、それらを含む配列・Hash）の `p`。何も出力せず対象外になる。`pp` は対象外のまま（`print` は段階49 で実装）
- テストプログラム: `p_basic.rb`、`p_raise.rb`、目標プログラム `p_trace.rb`。`tests/spinelean/p_object.rb` は `bin/spinelean check` が値オブジェクトの `p` を対象外として行番号付きで通知することの確認用

段階21（2026-12-01、`docs/decisions/2026-12-01-show-collections.md`）でも `Expr`・`HeapObj` は変更せず、配列と入れ子コレクションの表示（`puts`・式展開・`to_s`・`inspect`）を追加した。
`Correct.lean` の主張文面と凍結した主張は変えていない（`DenoteProof.lean` は無変更で通った。`puts`・式展開・組み込みメソッドは、評価器と翻訳が同じ関数 `putsO`・`interpO`・`arraySendO` などを呼ぶため）。
振る舞いが変わるのは、これまで `outOfModel` だった項目（下のもの）のみ。既存補題の文面は変えていない。

## 意味論の print・format・String#%（docs/decisions/2026-12-03-format-print.md）

- `print(a, ...)`: 引数を左から評価し、各引数の `to_s`（式展開と同じ。配列と Hash は `inspect`）を改行なしで連結して出力する。戻り値は nil（`printO`）。`printf(fmt, ...)` は `print(format(fmt, ...))`
- `format(fmt, a, ...)`・`sprintf`・`fmt % v`（`v` が配列リテラルなら要素を引数に展開）: 指示子 `%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%`、フラグ `-`・`0`・`+`・空白、幅、精度（`formatE`）。`%d` に Float を渡すと 0 方向へ切り捨て、nil は TypeError、引数不足は ArgumentError。余った引数は無視する
- `%f` の数字列は CRuby の `BSD__dtoa` のモード3（桁数が 14 以下なら倍精度の近道で計算し、余りが 1/2 から誤差幅以内なら偶数へ寄せる。`format("%.2f", 2.675)` は 2.68）。Spinel も同じ手順を実装している（`sp_float_round_ruby`）
- 意味論の対象外: `%e`・`%g`・`%c`・`%p`・`#` フラグ・`*`・`%<name>`・`%{name}`・`1$`、負の数を符号フラグなしで `%x`・`%o`・`%b` に渡す指定、`%d` への文字列、`%f` への文字列・無限大・NaN、非正規化数を 300 桁以上で出力する `%f`、`%s` へのオブジェクト、`String#%` への配列変数（リテラルでない配列）、値オブジェクトの `print`
- テストプログラム: `format_print.rb`（定理の対象）、`format_too_few.rb`、`format_nil_int.rb`。ランダム差分テストは `harness/format_check.rb`（`make check` では固定シード 600 行。作成時にシード 1〜26 の 4 万行以上で一致を確認）

## 意味論の配列と入れ子のコレクションの表示（docs/decisions/2026-12-01-show-collections.md）

- 配列の `to_s`・`inspect`・式展開: `[e1, e2]`（`inspectV?`）。要素の配列・Hash も入れ子で表示し、表示途中の配列・Hash が再び現れたら `[...]`・`{...}` とする（CRuby の `rb_exec_recursive`）。Hash の `to_s`・`inspect`・`puts`・式展開でも、値に配列・Hash を持てるようになった
- 配列の `puts`: 要素ごとに1行出力する（入れ子配列は平坦化する。空配列は何も出力しない。`nil` は空行。Hash 要素は `inspect` を1行で出力。自分を含む配列は `[...]` を1行で出力。`putsLinesV?`）
- Integer・Float・String・nil・true・false・Range の `inspect` と、nil・true・false・String・Range の `to_s`
- 意味論の対象外: 値オブジェクト・Proc を要素に持つ配列・Hash の表示（CRuby はアドレスを含む）、非 ASCII 文字を含む String の `inspect`、`p`・`print`・`pp`（`p` は段階29 で追加）
- テストプログラム: `show_basic.rb`、`show_recursive.rb`、Spinel バグの再現 `spinel_bug_puts_recursive_array.rb`（`# spinel-bug:`）と目標プログラム `show_table.rb`

段階20（2026-12-01、`docs/decisions/2026-12-01-each-with-index.md`）でも `Expr`・`HeapObj` は変更せず、組み込みメソッドと、`puts`・式展開における Hash 表示を追加した。
`Correct.lean` の主張文面と凍結した主張は変えていない（`DenoteProof.lean` の `blockSendO_congr` / `_eventually` の場合分けに1行ずつ追加した）。
振る舞いが変わるのは、これまで `outOfModel` だった項目（下のもの）のみ。既存補題の文面は変えていない。

## 意味論の each_with_index・Hash の表示・Float の sum（docs/decisions/2026-12-01-each-with-index.md）

- 配列・Range の `each_with_index { |x, i| ... }`: 要素と添字の2つをブロックに渡し、レシーバを返す（`eachIdxO`。配列は `each` と同じく毎回現在の長さを読み込む）。`break`・`next`・`return` は他のブロックと同じ
- Hash の `puts h`・`"#{h}"`・`h.to_s`: `{k => v, ...}`（CRuby 3.4 以降の形式。段階20 の `hashInspect?` は段階21 で入れ子表示対応の `inspectV?` へ置き換えた）。値は Integer・true・false・nil・String・Float・Range のみ。String の `inspect` は ASCII のみ（`"`・`\`・`#{`・`#$`・`#@` の前に `\`、名前付き制御文字は `\n` など、他の制御文字は `\u00XX`）
- Float を含む `sum`: Integer を正確に足したあと、最初の Float 以降は Kahan-Babuska 補正付きで足す（`kbStep`・`kbLoop`。CRuby の `rb_ary_sum` と `sum_iter_Kahan_Babuska`）。初期値が Float の `Array#sum(0.0)` は CRuby では補正なしの `+`（`plainFloatSum`）、Range・Hash の `sum(0.0) { }` は補正付き
- 意味論の対象外: 引数1つのブロックを渡す `each_with_index`、Hash の `each_with_index`、`each.with_index` などの Enumerator、配列・Hash・値オブジェクトを値に持つ Hash の表示、非 ASCII 文字を含む String の表示（CRuby ではロケールで変わる）、配列の `puts`、Spinel モードの `Array#sum(0.0)`（`spinel-array-sum-float-init`）、ブロックなしの `Range#sum(0.0)`、Integer と Float 以外を含む `sum`
- テストプログラム: `each_with_index.rb`、`each_with_index_error.rb`、`hash_puts.rb`、`float_sum.rb`、`float_sum_init.rb`（`known-diff`）、`float_sum_overflow.rb`（`known-diff`）と目標プログラム `index_stats.rb`

## 意味論の count・min・max・sort・inject（docs/decisions/2026-12-01-count-sort-inject.md）

- 配列: `count`・`count(x)`・`count { }`・`min`・`max`・`sort`（`min`・`max`・`sort` は全要素が Integer の場合）・`inject`・`reduce`（初期値あり・なし）。Range: `count`・`count { }`・`min`・`max`・`inject`・`reduce`。Hash: `count`・`count { |k, v| }`
- `count(x)` は要素ごとに `e == x` を左から評価する。`inject` は CRuby の `inject_i` と同じく途中結果を保持し、空で初期値がなければ nil。`sort` は挿入ソート
- 意味論の対象外: Integer 以外を含む配列の `min`・`max`・`sort`、ブロック付きの `sort`・`min`・`max` と `sort_by` など、`count(x)` での Float 比較、Hash の `inject`・`min`・`max`・`sort`、Symbol の `inject(:+)`、引数1つのブロックを渡す `inject`、Spinel モードで int64 に収まらない `Range#count`
- テストプログラム: `enum_fold.rb`、`enum_fold_ctl.rb`、`enum_fold_errors.rb` と目標プログラム `fold_stats.rb`、Spinel バグの再現 `empty_range_inject.rb`（`# spinel-bug:`）

## 意味論の map・select・reject・sum（docs/decisions/2026-12-01-map-select-sum.md）

- 配列・Range: `select`・`filter`・`reject`・`sum`・`sum(s)`（ブロックあり・なし）。Hash: `map`・`select`・`filter`・`reject`（デフォルト値 nil の新しい Hash）・`sum { |k, v| }`・`sum(s) { |k, v| }`
- `sum` は Integer だけを左から1つずつ足す（Spinel モードは途中オーバーフローで RangeError）。ブロック付き `sum` が Spinel モードでオーバーフローする場合と、`Range#sum` が Spinel モードでオーバーフローする場合・要素数が 2^30 個を超える場合は意味論の対象外
- 配列の `select` はブロック実行後の要素を、`reject` はブロックに渡した要素を残す。Hash の `select`・`reject` は Hash のコピーに対して反復する。Hash の `map`・`sum` は `each` と同じく反復中の新規キー追加で RuntimeError
- 意味論の対象外: Float・String・nil の `sum`、ブロックなしの Hash の `sum`、`count`・`min`・`max`・`sort` など、配列要素を分解するブロック引数
- テストプログラム: `enum_basic.rb`、`enum_mutation.rb`、`sum_overflow.rb`、`sum_block_overflow.rb`、`range_sum_overflow.rb` と目標プログラム `enum_stats.rb`、Spinel バグの再現 `enum_capture_spinel.rb`・`hash_map_add_key.rb`・`range_sum_huge.rb`・`hash_fetch_default_lazy.rb`・`empty_hash_literal_key.rb`（`# spinel-bug:`）

## 意味論の Range・範囲のパターン・until（docs/decisions/2026-12-01-range-until.md）

- Range は両端が Integer のものに限る（`Value.range`。ヒープに置かない不変の値）。`include?`・`member?`・`cover?`・`===`・`first`・`last`・`each`・`map`、`puts` と式展開（`1..5`）、`==`（両端と `...` かどうかで比較）
- `include?` などに Float を渡すと正確に比較し、数値以外の値は false（CRuby と Spinel で確認済み）。ユーザー定義クラスのオブジェクトは意味論の対象外
- `case` のパターンとして、Integer リテラルを両端にした範囲に対応（`pat === v` は `cover?`）
- `until c ... end`・`b until c` は `harness/ast.rb` が `while !c` に読み替える（下の信頼する基盤を参照）。後置の if・unless・while は段階1から Prism が同じノードにするため読めていた
- テストプログラム: `range_basic.rb`、`range_cover.rb`、`range_int64_edge.rb`、`case_range.rb`、`case_range_big_pattern.rb`、`until_modifier.rb` と目標プログラム `grades.rb`。ランダム差分テストも範囲パターン・`(lo..hi).include?(e)`・両端が式の `(a..b).each` を生成する

## 意味論の return（docs/decisions/2026-12-01-return.md）

- メソッド本体（トップレベルメソッドとクラスのインスタンスメソッド。ブロックを受け取るメソッド自身の本体を含む）での `return` / `return e`。if・case・while・until・組み込みブロック（`each`・`map`・`times`、Range の `each`・`map`）の内側からも現在のメソッドを抜ける。lambda 本体内の `return` は lambda の戻り値になる
- 意味論の対象外: `yield` で呼ばれるブロック内の `return`（Ruby ではブロックを書いたメソッドから戻る）と、proc 本体内の `return`（評価器の `noRetO`）
- 読み込まない構文（`harness/ast.rb` が `Unsupported`）: トップレベルの `return`（CRuby ではプログラムを終了する）、`initialize` 内の `return`（`new` の戻り値は変わらない）、値が2つ以上の `return`
- CRuby と Spinel で一致を確かめた項目（2026-12-01）: 上のすべてに加え、`yield` で呼ばれるブロックの `return`・トップレベルの `return`・`initialize` の `return`（読み込まない構文も含む）
- テストプログラム: `return_basic.rb`、`return_overflow.rb`（`known-diff`）と目標プログラム `early_return.rb`。ランダム差分テストもメソッド本体に `return (e) if c` を生成する

## 意味論のブロックなしの step（ArithmeticSequence。docs/decisions/2026-12-04-arith-seq.md）

- Integer・Float の `step(limit, step = 1)`・Range の `step(s)`・`(Range のリテラル) % s` をブロックなしで呼ぶと、内部配列 `[元のレシーバ, 始まり, 終わり, 幅, 端を含まないか]` の `%aseq_y` を保持した Enumerator を作る。幅が 0 なら生成時に ArgumentError
- `begin`・`end`・`step`・`exclude_end?`・`size`・引数なしの `first`・`last`・`last(n)`・`==` は CRuby の `arith_seq_*` を写して実装した。`each` は自身を返す。ほかは Enumerator メソッドとして動く（値は段階45・47 のブロック付き `step` と同じ列）
- 意味論の対象外: 数値以外の終わりや幅、NaN の幅、Float が絡む `last`、他の Enumerator の `size`・`begin` など（段階84 までは終わりのない列とキーワード引数も対象外）
- Range の `begin`・`end`・`exclude_end?` も追加した
- テストプログラム: `arith_seq.rb`、`spinel_bug_arith_seq_array.rb`（`spinel-bug`）。ランダム差分テストは `harness/arith_seq_check.rb`

## 意味論の終わりのない step とキーワード引数の step（段階84。docs/decisions/2026-12-04-endless-step.md）

- ブロック付き数値の `step` は `numStepO`（CRuby の `num_step`）。終わりが nil（`b.step { }`・`b.step(nil, s) { }`）なら終わりのない列になる。始まりと幅が Integer なら `a + i * s` を渡し続け、Float が絡めば終わりを幅の向きの ±無限大にした `ruby_float_step` を使う。終わりが幅の向きの Float 無限大で始まりと幅が Integer のときも Integer を渡す。幅が 0 なら ArgumentError
- ブロックなしの終わりのない `step` は終わりが nil の ArithmeticSequence。`size` は Infinity、引数なしの `first` は始まり、`last` は RangeError
- キーワード引数の `step`（`to:`・`by:`）は位置引数の `step(終わり, 幅)` と同じ。`to:` がなければ終わりは nil、`by:` がないか nil なら幅は 1
- 意味論の対象外: Fixnum の範囲（±2^62）を越える値を渡す終わりのない Integer の `step`（CRuby は C の long で加算して値が壊れる）、始まりか幅が Fixnum でない終わりのない列（CRuby は Float で回す）、終わりのない Range
- spinelean の Ruby の外（`harness/ast.rb`）: `to:`・`by:` 以外のキー、`x.step(e, to: m)` など CRuby が ArgumentError にする記述、`step` という名前のメソッドを定義したプログラムでのキーワード引数 `step`
- テストプログラム: `endless_step.rb`、`spinel_bug_step_by_only.rb`・`spinel_bug_step_float_inf_limit.rb`・`spinel_bug_float_step_endless_block.rb`（`spinel-bug`）。ランダム差分テストは `harness/arith_seq_check.rb` の kw_endless


## 意味論のブロックが例外で抜けたときの呼び出し元の変数（段階92。docs/decisions/2026-12-05-uniq-receiver-mut.md）

- ブロックが例外を起こしたとき、それまでにブロックが書き換えた呼び出し元の変数（`frames`）を保持する。段階91 まではブロック開始時の状態に戻していたため、Enumerable 本体（`group_by`・`find`・`min_by`・`uniq` など）や `@xs.each { |x| yield x }` の形の `each` に渡したブロックでの書き換えが消えていた
- Hash の `uniq`（`each`）は、ブロックが書き換えた未読エントリの値を読む。`each` 実行中に新しいキーを追加すると RuntimeError（段階17 から）
- 意味論の対象外（変更なし）: `each` 実行中の Hash#delete
- テストプログラム: `uniq_receiver_mut.rb`（`spinel-bug`、reports/2026-12-05-enum-uniq-reads-first.md）、`block_exc_outer_vars.rb`

## make coverage で見つけた食い違いの修正（2026-12-05。docs/decisions/2026-12-05-coverage-mismatches.md）

- クラスのメソッドと initialize の既定引数（`ClassMember.toMethod` が既定値を捨てていた）、引数なしの `Data#with`（受け手そのもの）、
  `String#-@`（同じ文字列）、`Range#cover?` に Integer の Range を渡す形（`rangeCoverRange`）
- **意味論の対象外**: `zip` に意味論が受け取れる数（3 つ）より多い引数を渡す形（`variadicArityTag`。これまでは ArgumentError）
- **spinelean の Ruby の外**（`harness/ast.rb`）: ブロックを使う上のメソッドへの `super`（意味論の `super` はブロックを渡さない）、
  このファイルで定義していない組み込みのクラス・モジュールの `new`、トップレベルで代入していない定数の参照（モジュールの本体で代入した同じ名前の定数があっても）
- テストプログラム: `coverage_fixes.rb`

## ブロックなしの Hash#uniq（段階93。docs/decisions/2026-12-05-uniq-plain-bag.md）

- ブロックなしの `Hash#uniq` を意味論に足した。CRuby は組の配列 `[k, v]` を作業用の Hash のキーにするが、Hash のキーは `eql?` で
  どれも違うので組の配列もどれも違い、結果は `to_a` と同じになる。意味論は Hash の `uniq` の本体を `hashUniqE`（ブロックがあれば
  Enumerable#uniq の本体 `enumUniqE`、なければ `to_a` の本体 `enumToAE`）にした。段階92 までは意味論の対象外だった
- ブロックなしの Range・`include Enumerable` の `uniq` は変えていない（Enumerable#uniq の本体）
- テストプログラム: `uniq_plain.rb`

## Float の Range（段階97。docs/decisions/2026-12-05-float-range.md）

- 端の少なくとも一方が Float の Range（`Value.frange`。端は `RangeEnd`）を足した。NaN の端は ArgumentError「bad value for range」
- 繰り返さないメソッド: `include?`・`member?`・`cover?`・`===`（Integer と Float は正確に比べる）、`begin`・`first`・`end`・`last`・
  `exclude_end?`、`min`・`max`（CRuby の `range_min`・`range_max` の場合分け。端を含まない Float の終わりの `max` は TypeError）、
  `to_s`・`inspect`、`==`・`!=`（両端を `==` で比べる。`(1..2) == (1.0..2.0)` は true）、`case/when` の Float の範囲のパターン
- `step`: ブロックつきは `ruby_float_step`（段階47 の `fstepO`）、ブロックなしは ArithmeticSequence（段階81 の本体）
- 始まりが Float の Range を繰り返すメソッド（`each`・Enumerable の本体・`map`・`sum`・`count`・`size`・`first(n)` など）は
  TypeError「can't iterate from Float」
- **意味論の対象外**: 始まりが Integer で終わりが Float の Range を繰り返すこと、`cover?` に Range を渡す形（Integer の Range の受け手に
  Float の Range を渡す形も）、`minmax`、`hash`・`eql?`、Hash のキー、終わりのない Range（前の3つは段階98 で入れた）
- テストプログラム: `float_range.rb`・`float_range_spec.rb`・`spinel_bug_float_range_end.rb`・`spinel_bug_float_range_each.rb`

## Float の Range の残り（段階98。docs/decisions/2026-12-05-float-range-more.md）

- `minmax`（ブロックなし）: Integer の Range と同じ本体 `[self.min, self.max]`（CRuby の `range_minmax`）。`(1.0...2.0).minmax` は
  `max` の TypeError
- `cover?` に Range を渡す形: CRuby の `r_cover_range_p` を写した `coverRangeR`（端は Integer か Float。受け手が Integer の Range でも
  Float の Range でも）。両端が Integer のときは従来の `rangeCoverRange` と同じ値（`coverRangeR_int`）。`include?`・`member?`・`===` に
  Range を渡すと false
- 始まりが Integer で終わりが Float の Range（`1..2.5`）の繰り返し: ブロックつきの `each` は CRuby の `range_each_func` と同じく、
  始まりから1つずつ増やした Integer を終わりと正確に比べ、越えない（端を含まなければ届かない）うちに渡す（`frangeNext`）。ほかの
  繰り返すメソッドは Enumerable の本体に渡す（`frangeBlockFallback`。ブロックなしは段階97 から）
- **意味論の対象外**: `1..2.5` のブロックなしの `sum`・`count`・`size`・`first(n)`・`last(n)`、`minmax` のブロックつき、`hash`・`eql?`、
  Hash のキー、終わりのない Range
- テストプログラム: `float_range_more.rb`・`float_range_more_spec.rb`・`spinel_bug_float_range_cover_range.rb`・
  `spinel_bug_int_float_range_methods.rb`

## `1..2.5` のブロックなしの繰り返しと端のない Range（段階99。docs/decisions/2026-12-05-endless-range.md）

- 始まりが Integer で終わりが Float の Range のブロックなしの `sum`（`sum(s)` も）・`count`・`size`: `sum` は終わり以下（端を含まなければ
  未満）の最大の Integer までの Integer の Range の和（`frangeSumE`）。`size`・`count` は CRuby の `range_size` と同じく
  `ruby_float_step_size(a.to_f, f, 1.0, excl)`（`frangeSizeF`。倍精度で数える）。終わりが +Infinity なら `size`・`count` は Infinity、
  `sum` は終わらないので意味論の対象外。Spinel モードの Infinity の `size`・`count` は意味論の対象外（Spinel が Integer を返す。
  `reports/2026-12-05-range-size-infinity.md`）
- `Range#first(n)`: Integer の Range も Float の Range も、CRuby の `range_first` を写した本体 `rangeFirstM`（`builtinEnumTable` の
  `Range#first`。始まりが nil なら RangeError、引数なしなら始まり、`n` が負なら ArgumentError、そうでなければ `each` で `n` 個まで集める。
  Integer でない `n` と `2^24` 以上の `n` は意味論の対象外）。Integer の Range の `first(n)` はこれまで意味論の対象外だった
- 端のない Range: `RangeEnd` に `nil` を足し、`1..`（`1..nil`）と `..5` を `Value.frange` で表す。`to_s`・`inspect`（`"1.."`・`"..5"`）、
  `begin`・`end`、`first`・`min`（始まりのない Range は RangeError）、`last`・`max`（終わりのない Range は RangeError。`(...3).max` は 2）、
  `cover?`・`include?`・`member?`・`===`（端のない側は比べない）、`==`（端のない側どうしは等しい）、`count`（Infinity）、`size`
  （終わりのない Integer 始まりは Infinity、始まりが nil か Float なら TypeError）、`to_a`・`entries`（終わりのない Range は RangeError）、
  `each`（終わりのない Integer 始まりは止まらない。始まりが nil なら TypeError「can't iterate from NilClass」）と Enumerable の本体
  （`find`・`take`・`first(n)`・`each_with_index` など）、ブロックつきの `step`（終わりのない Integer 始まりで Integer の幅なら
  `a.step(nil, d)` と同じ値を渡す）、`case/when` の端のない範囲のパターン（`80..`・`..59`）
- **意味論の対象外**: 端のない Range を受け手にした `cover?(Range)`、`last(n)`（始まりが Integer で終わりが数のもの。段階100 で入れた）、`nil..nil`、
  Integer でも Float でもない端（`"a"..`）、終わりのない Range の `sum`
- テストプログラム: `endless_range.rb`・`endless_range_spec.rb`・`spinel_bug_range_size_infinity.rb`・`spinel_bug_beginless_range_first.rb`

## `Range#last(n)`・`Array#first(n)`・`last(n)`（段階100。docs/decisions/2026-12-05-range-last.md）

- `Range#last`: CRuby 4.0.4 の `range_last` を Range 専用の本体 `rangeLastM` に写し、`last` を（引数のあるなしによらず）その本体に渡す。
  終わりが nil なら RangeError、引数なしなら終わり、終わりが Integer で始まりが Integer か nil なら `rb_int_range_last`
  （`rangeIntLastE`: 端を含まなければ終わりを1つ減らし、空なら `n` を調べる前に `[]`、負の `n` は ArgumentError、始まりがあれば `n` を
  長さに縮め、`終わり - n + 1` から終わりまで）、ほかは `to_a` の `last(n)`。`evalSend`・`frangeSend` の引数なしの `last` の場合は消した
- `Array#first(n)`・`last(n)`（`ary_take_first_or_last_n`。`aryFirstLastN`、`arraySendO` の catch-all から呼ぶ `arraySendMore`）
- **意味論の対象外**: Integer でない `n`、long に収まらない `n`、縮めたあとで `2^24` 以上の `n`。Spinel モードで終わりから `n` を引くと
  int64 を越える Range（意味論は RangeError、Spinel は C の符号つきのあふれ）
- テストプログラム: `range_last.rb`・`range_last_spec.rb`・`spinel_bug_range_last_arg_order.rb`

## `with_index` の Enumerator の `each`（段階103。docs/decisions/2026-12-05-endless-with-index.md）

- ブロックなしの `with_index(offset)` が返す Enumerator にブロックを渡す `each`: 受け手の Enumerator の `%with_index_each(offset)`
  （`enumrOwnMethods`）に渡し、`each_with_index` と同じ本体 `enumrWithIndexE` を `offset` から数える形で使う。これまでは意味論の対象外だった
- ~~**意味論の対象外**: 元のメソッドがブロックの値を使う（`enumrValueKinds`。`map` など）`with_index` の Enumerator の `each`~~
  （段階105 で意味論に入れた。下の節）
- テストプログラム: `endless_with_index.rb`

## ブロックの値を使うメソッドを覚えた Enumerator の `each`・`each_with_index`（段階105。docs/decisions/2026-12-06-enumerator-block-value.md）

- `[1, 2].map.each { ... }`・`xs.map.with_index(1).each { ... }`・`xs.map.each_with_index { ... }` など、覚えたメソッドがブロックの値を
  使う（`map`・`select`・`reject`・`filter_map`・`flat_map`・`with_index` など）Enumerator の `each`・`each_with_index`・`%with_index_each`。
  `enumrValueKinds` と対象外の枝を消し、覚えたメソッドにブロックを渡す（ブロックの値は `with_index` の本体を通って元のメソッドに返る）
- `harness/ast.rb` は `each`・`each_with_index` のブロックの最後の文を値を使う位置として読む。値を使う位置の多重代入は、右辺が2つ以上で
  左辺と同じ数、名前がすべて違う形だけ `a, b = x, y; [a, b]` に読む
- テストプログラム: `map_with_index_each.rb`（Spinel は `e = xs.map.with_index(1); e.each { ... }` で元の要素を返し、`xs.map.each_with_index { ... }` で
  NoMethodError。どちらも既知の下書き）

## 端のない Range の `reverse_each`（段階114。docs/decisions/2026-12-06-select-exc.md）

- 意味論の誤りの修正: 始まりのない Range の終わりが Integer なら、`reverse_each` は終わり（端を含まなければその1つ前）から1ずつ減らして
  渡し続ける（CRuby 4.0.4 の `range_reverse_each` の `NIL_P(beg)` の枝。終わりのない `step` の `infStepO` と同じ値で、Fixnum を越えたら
  意味論の対象外）。終わりのない Range の `reverse_each` は TypeError「can't iterate from NilClass」。これまではどちらも Enumerable の
  `reverse_each` に渡していたので、前者は `each` が TypeError、後者は止まらなかった（`make coverage` の Spinel のテスト
  `range_beginless_reverse_each.rb` で見つかった）。`frangeBlockFallback` は終わりの端も見る
- ブロックなしの `(..5).reverse_each`（Enumerator）は意味論の対象外のまま。String の Range も対象外なので、`range_beginless_reverse_each.rb`
  は不一致から「意味論の対象外」に変わった
- テストプログラム: `range_reverse_each_nil.rb`・`range_reverse_each_more.rb`（Spinel はコンパイル時に断る）

## ブロックなしの `reverse_each` と Array 自身の `reverse_each`（段階115。docs/decisions/2026-12-06-reverse-each.md）

- Array・Range・Hash のブロックなしの `reverse_each` は、`reverse_each` を覚えた Enumerator を返す（`enumrKinds` の末尾、`enumrWrapNames`）。
  Range の端のない形も、作るだけなら例外にならない
- Array の `reverse_each` を、CRuby 4.0.4 の `rb_ary_reverse_each` の写し（`aryReverseEachM`）にした。これまでブロックつきでも意味論の
  対象外だった。渡したあとで配列が添字より短くなっていたら、新しい終わりから続ける
- 配列の `reverse_each` の Enumerator の `next` は意味論の対象外（回し直しが Fiber の添字と食い違いうる。`enumrNextOkE`）
- Enumerator を受け手にする `reverse_each` と、`include Enumerable` のクラスのブロックなしの `reverse_each` は対象外のまま
- テストプログラム: `reverse_each_enum.rb`・`reverse_each_spec.rb`（CRuby・Spinel・意味論で一致）、`range_reverse_each_more.rb` に追記、
  `spinel_bug_array_reverse_each_shrink.rb`（Spinel は縮めた配列の範囲の外を読む。T10）
