# 2026-11-30 ヒープ・Array・attr_accessor・外に出ないブロックを足す（BalasRuby 段階4）

段階4の計画（plans/microspinel-plan.html）: ヒープ、attr_accessor、インスタンス変数の再代入、
Array（リテラル・`[]`・`[]=`・size・push）、外に出ないブロック（each・map・times）。
目標は、二分探索・挿入ソート・スタックのクラスの仕様の証明。進め方は「分離論理は作らず、ヒープをそのまま書いた素朴な補題で始め、
つらくなったら判断を記録して見直す」（コーディネーター経由の依頼、2026-11-30）。

## 決めたこと

1. **ヒープ**: `St.heap : List HeapObj`。番地はリストの位置で、作ったものは末尾に足す（`allocO`）。消さない（GC はない）。
   `HeapObj` は `.fields`（インスタンス変数の表）と `.arr`（配列の要素）の2種類。参照は `Value.ref cls a`（配列は `cls = "Array"`）
2. **ヒープに置くクラス**: `attr_writer` / `attr_accessor` があるか、initialize の外でインスタンス変数に代入するクラス（`ClassDef.mutable`）。
   そうでないクラスは段階3のまま値オブジェクト（`Value.obj`）にする。作った後で変わらないので、同一性を見る操作がなければ値と区別できず、
   段階3の定理もそのまま使える。ヒープに置くクラスの initialize は、先頭で作りかけの値オブジェクトをヒープに移す
   （`MethodDef.allocFirst`: `%ctor = %ctor.%alloc`。`%alloc` は Ruby のメソッド名にならないので Ruby のプログラムからは呼べない）
3. **attr_writer / attr_accessor**: `attr_writer :x` は `C#x=(self, %v)`、本体は `@x = %v`。`attr_accessor` は reader と writer の両方
4. **インスタンス変数**: いまのオブジェクトがヒープにあれば（`curRef`）、読み書きはヒープの `.fields`。どのメソッドの中でも代入できる。
   段階3の値オブジェクトは今までどおり initialize の中だけ。`curFields` は `%ctor` がオブジェクトでない値に束縛されていれば `none`
   を返すように直した（`%ctor` が参照のときに `self` を見に行かないため）
5. **`==`**: ヒープの参照同士は番地で比べる（`BasicObject#==`）。ただし配列同士は `Array#==` が要素を比べるので、
   番地が違えば意味論の対象外にした（同じ番地なら true）。（段階75 で要素で比べるようにした。docs/decisions/2026-12-03-array-eq.md）値オブジェクトを含む組は段階3と同じく対象外。配列が左辺の
   `+` などは対象外（NoMethodError ではなく、Array に定義のあるメソッドなので）（段階77 で配列どうしの `-` を足した。docs/decisions/2026-12-03-array-index-delete-uniq.md）
6. **Array のメソッド**（`arraySendO`）: `size`・`length`・`[]`（Integer 1つ。範囲外は nil、負は後ろから）・
   `[]=`（末尾より後ろは nil で埋める。先頭より前は IndexError で、メッセージも CRuby / Spinel と同じ）・`push`（1つ。配列を返す）・
   `pop`（空なら nil）。計画にない `length` と `pop` はスタックの例で使うので足した。これ以外の組は対象外
7. **ブロック**: 外に出ない（Proc にならない）ブロックだけ。`each`・`map`・`times` の呼び出しにだけ書ける（`harness/ast.rb` の `BLOCK_SENDS`）。
   - 引数は0個か1個。2個以上は配列の分解が絡むので対象外。ブロックの中だけの変数の宣言（`|x; y|`）は読まない
   - ブロックの本体は呼び出した側のローカル変数の上で動く。ブロックの引数とブロックの中で初めて代入した変数（Prism の locals）は、
     毎回の後で呼び出し前の状態に戻す（`restoreVars`。同名の外の変数は隠れて、ブロックの後で元の値に戻る）
   - `each` と `map` は、毎回いまの配列の長さを読み直す（ブロックの中の `push` で伸びた分も回る。CRuby・Spinel とも同じことを確認）
   - 繰り返しの上限は fuel（while と同じ）
   - `each` は配列を、`times` はレシーバの数を返す。`map` は新しい配列を作る
8. **`yield`（ユーザー定義のメソッドにブロックを渡すこと）は今回入れない**。ブロックを値として呼び出し先に渡す仕組みが要り、
   目標の3つのプログラムには不要なので、次の段階の候補にした
9. **`hasWhile`**: ブロックの呼び出しは `true` にした。繰り返しで整数が増えうるので、Spinel の昇格の後処理
   （docs/decisions/2026-11-30-while.md）を while と同じように適用する
10. **翻訳**（`RubyM.lean`）: `arrLit vs`、`blockM ps ls body`（引数の値のリストを受け取る Lean の関数）、
    `sendBlock v f vs blk` を足した。読める Lean のコードでは `a.each { |x| ... }` は
    `sendBlock (← var "a") "each" [] (blockM ["x"] ["x"] (do ...))` になる

## 凍結済みの主張への影響

`Correct.lean` の主張の文面は一行も変えていない。`Value`・`Expr`・`ClassMember`・`St` に構成子やフィールドが増えたので、
`DenoteCorrect` / `RunDenoteCorrect` などの全称の主張は、より多くのプログラムについて述べるようになった（強めの方向）。
証明は `eval_arr` / `eval_sendBlock` と、ブロックの congruence・eventually の補題（`blockO_*`・`blockLoop_*`・`blockSendO_*`）を足して広げた。
`St` に `heap` が増えたが、ヒープを使わない既存のプログラムでは空のままで、既存の構成子の振る舞いは変わらない。

凍結していない補題の主張は次のように変えた（呼び出し側はすべて直した）:

- `table_call_pure`（`RubyMLemmas.lean`）: 「ヒープも変えない」前提 `hheap : st2.heap = st.heap` を足した（自動で埋まる引数 `:= by rfl`）。
  ヒープを書き換えるメソッドで、状態を変えないと誤って結論できないようにするため
- `dispatch_obj`・`dispatch_reader`: メソッド名が `%alloc` でない前提 `ha`（自動で埋まる引数 `:= by decide`）
- `newObj_of_body` / `newObj_of_body'`（`ObjectLemmas.lean`）: `hheap`
- 段階1・2の while の不変条件（prime・collatz・fizzbuzz・reverse）は、出力だけでなく `(出力, ヒープ)` の組を保つ形にした

段階1〜3の例の定理（`Balas.*_rb` など）の主張は変えていない。

## 証明した仕様（`HeapExamples.lean`）

ヒープについての補題は分離論理を使わず、番地と中身をそのまま書いた（`HeapLemmas.lean`: `arr_*_run`、`arrGet_set_ne`、`each_arr_inv` など）。
3つのプログラムの規模では、「ほかの番地は変わらない」を `List.set` の補題で示すだけで足り、分離論理が要る場面はなかった。

- 二分探索（`binary_search.rb`）: 整列済みの整数の配列について、`bsearch(a, x)` は x の最初の位置か、なければ -1 を返し、
  ヒープも出力も変えない（`bsearch_call`。Spinel モードは長さが 2^62 以下）
- 挿入ソート（`insertion_sort.rb`）: `insertion_sort(a)` は配列をその場で、整列済みかつ元の要素の並べ替え（`List.Perm`）にし、
  同じ配列を返す。ほかの番地は変えない（`insertion_sort_spec`）
- スタック（`stack.rb`）: 表し方 `StackAt h r b xs`（番地 `r` のオブジェクトの `@items` が番地 `b` の整数の配列 `xs`、`@size` がその長さ）で、
  `new`・`push`・`pop`・`peek`・`empty?`・`size`・`sum`（each のブロックで足す）がリストの操作どおりに動き、`r` と `b` 以外の番地を変えない
- 3つとも、ファイル全体の出力を両モードで証明した（`*_rb_program`。ある fuel で計算し、`runProgram_of_fuel` でそれ以上のすべての fuel に広げる）

## 差分テスト

`tests/programs/` に `array_basic.rb`（エイリアス・範囲外・pop・入れ子の配列）、`array_index_error.rb`、`block_basic.rb`
（ブロックの変数の範囲・each の中の push・入れ子のブロック）、`object_mutable.rb`（attr_accessor・エイリアス・`==`）と
目標の3つを足した。CRuby・Spinel・意味論の両モードで一致し、新しい既知の差分はない。
