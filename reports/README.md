# reports/ — Spinel への報告候補の一覧（段階37 で整理）

ここにあるのは matz/spinel への報告の**下書きだけ**です。未提出で、自動で issue や PR は立てません。提出はユーザーが判断します。
対象は Spinel 2026.10.25 (2814693f6)、比較の基準は CRuby 4.0.4。78件の下書きを、原因が同じとみられるものにまとめ、優先度をつけました。
upstream（matz/spinel の master）で直ったかは `make upstream-check`（`harness/upstream_check.rb`）で調べる。下書きの ```ruby のコードが、固定版で CRuby と違い upstream で一致すれば「直った」。正しい答えが CRuby と違うブロック（Spinel の固定長の Integer の決まりで決まるものなど）は、直前に `<!-- upstream-check expect-stdout:` と `-->` の行で囲んで正しい stdout を書く。
`make check` の `reports-check`（`harness/check_reports.rb`）が、`reports/*.md` がこの一覧に1つずつ載っていることを検査します。

## 優先度の付け方

- **S**: CRuby と同じに動くふつうの書き方で、エラーなしに違う結果が出る（気づきにくく、実害が大きい）
- **A**: Spinel のコンパイラがクラッシュする、またはふつうの書き方が C のコンパイルエラーや拒否になる（気づける）
- **B**: 副作用のある引数や端の値など、少し変わった書き方で結果や順番が変わる
- **C**: 端の値・表示の違い、または意図的な仕様差かもしれないもの（報告ではなく質問の形がよい）

## 提出のまとめ方（案）

同じ原因とみられるものは issue 1本にして、再現コードを並べるのがよさそうです。下の「束」が1本の issue の単位で、78件が29本になります。

| 束 | 優先度 | 題の案 | 含む下書き | 一緒にする理由 |
|---|---|---|---|---|
| T1 | S | ブロックの中で受け手・上限の変数を書き換えると回数が変わる | times-receiver-reevaluated, upto-limit-reread | 同じ形。`n.times { n = 1 }` と `1.upto(n) { n = 1 }`。受け手・上限を毎回読み直す |
| T2 | S | proc の中の `return`・`block_given?` が外側のメソッドの文脈を見失う | nested-proc-return, block-given-in-proc | どちらも proc / lambda の中で外側のメソッドの文脈を見失う |
| T3 | S | `Float#round` が型の分からない値や特定の桁数で CRuby と違う | float-round-poly-receiver, float-round-literal-digits-negative-zero, float-round-15-digits, float-round-negative-digits | `Float#round` の実装の差。poly-receiver は半分切り上げの補正を飛ばす（最も影響が大きい）。残りは端の桁数。poly-receiver だけ先に別 issue にしてもよい |
| T4 | A | yield の結果の型が呼び出しごとに違うとき C がコンパイルエラーになる | blockless-yield-untyped, yield-block-return-nilable, proc-arg-yield-poly, nested-block-call-arg, yield-break-poly-result, block-param-never-yielded | どれも「同じメソッドを違う型の呼び出しから使うと yield / b.call の結果の型が決まらず、sp_RbVal と sp_int が混ざる」形（block-param-never-yielded は、呼ばれないブロックの引数の型が決まらない形）。型推論の同じ欠陥の可能性が高い |
| T5 | A | 自動で Bignum に昇格しうる Integer で、op-assign や `chr`・`upto`・`downto` が使えない | opassign-promoted-index, promoted-int-methods-refused | どちらも「昇格しうる Integer」の経路が一部のメソッド・代入に対応していない |
| T6 | A | 空のコレクションと nilable の型推論 | empty-hash-literal-string-key, hash-fetch-nilable-default | どちらも `{}` や nilable の値の型推論で、Integer のはずが String や RbVal になる |
| T7 | A | コンパイラが `"#{}"`（空の埋め込み）でクラッシュする | empty-interpolation-crash | 1行で再現でき、直し方も小さい。出しやすい |
| T8 | B | 引数・Hash リテラル・Range の端の評価の順番と回数 | call-argument-evaluation-order, binop-nil-arg-checked-first, hash-literal-value-call-before-key, range-each-break-endpoints, neg-proc-call-twice | 副作用や例外のある式の順番・回数が CRuby と違う。call-argument-evaluation-order と binop-nil-arg-checked-first は同根（C の引数評価順任せ）。neg-proc-call-twice と range-each-break-endpoints の「2回評価」は別の原因の可能性があるので、本文で分けて書く |
| T9 | B | 呼び出しの前に評価されるはずの引数が評価されない | blockless-yield-skips-args, hash-fetch-default-lazy | どちらも引数が評価されず、CRuby が出す例外や出力が出ない |
| T10 | B | 反復の最中のコレクションの書き換え | select-reject-reread, hash-map-add-key, hash-each-add-key-kept, zip-arg-not-copied, array-take-while-live, enum-uniq-reads-first, array-reverse-each-shrink | どれも反復中に元のコレクションを書き換えたときの扱い（値の読み直し、新しいキーの追加を検出しない）。段階46 で、Hash#each の RuntimeError のあとにキーが残ることを足した。段階47 で、Array#zip が引数の配列を写さずに読むことを足した。段階68 で、Array#take_while・drop_while がブロックの書き換えを結果に映さないことを足した。段階92 で、Hash と include Enumerable のクラスの `uniq` が要素を先に全部読み、ブロックの書き換えを見ず新しいキーでも RuntimeError にならないことを足した（include Enumerable の形は T15 と同じ原因とみられる）。段階115 で、Array#reverse_each がブロックが縮めた配列の範囲の外を読むことを足した |
| T11 | B | Integer のあふれを検出しない経路 | constant-divisor-overflow-wraps, int-round-digits-overflow, range-sum-truncated | README の「int64 を超えたら RangeError」に反して、静かにラップ・切り捨てする経路 |
| T12 | C | 小さな違い（質問として出す） | to_i-0d-prefix, empty-range-inject, puts-recursive-array, class-before-definition, chr-control-inspect, array-sum-float-init, range-to-h-blockless, enum-zip-noarg-yields-array | 独立した端の違い。chr-control-inspect と array-sum-float-init は意図的な仕様差かもしれないので、まず質問にする。to_i-0d-prefix と empty-range-inject は直しが小さいので、単独で出してもよい |
| T13 | B | `rescue => @ivar` がインスタンス変数に代入しない | rescue-ivar-reference | 段階39 で見つけた1件。ローカル変数なら正しく動く |
| T14 | C | ユーザーのクラスの Comparable の端の違い | integer-eq-comparable-reverse, comparable-clamp-arity | 段階43 で見つけた2件。どちらも include Comparable したクラスで、ふつうの書き方（2引数の clamp・`obj == 1`）は CRuby と一致する |
| T15 | B | ユーザーのクラスの Enumerable の打ち切り | enumerable-each-not-stopped, enum-slice-break-value, enum-to-h-message | 段階44 で見つけた。include Enumerable したクラスで、map・select・inject の break、引数なしの any?・all?・none? の打ち切り、min・sum の例外が each を最後まで回してから効く。each に副作用がなければ結果は同じ。段階45 で、each_slice・each_cons の break の値が捨てられることと、to_h のメッセージの違いを足した。段階46 で、to_h のメッセージの違いが組み込みの Range にもあることを確かめた |
| T16 | A | 組み込みのコレクションの Enumerable のブロックの値つき break | enum-break-value-refused | 段階46 で見つけた。inject(init)・find_index・any? のブロックの `break v` をコンパイルで断り、いつも break する sort_by は NoMethodError になる |
| T17 | S | chunk_while・slice_when のブロックの扱い | chunk-while-next-value, slice-when-one-param | 段階48 で見つけた。条件つきの `next v` の値が使われず、エラーなしに違う区切りになる（S）。引数1つのブロックは実行時の NoMethodError（こちらは C 相当なので本文で分ける） |
| T18 | S | chunk の特別なキーと Enumerator・NaN の端の違い | chunk-special-keys, enumerator-map-each-with-index, array-min-nan, with-index-enumerator-each-value | 段階50 で見つけた。段階103 で、`map.with_index(off)` の Enumerator の `each` がブロックの値を使わない（S）ことを足した。chunk のブロックの nil・:_separator・:_alone をふつうのキーにしてエラーなしに違う区切りになる（S）。map の Enumerator の each_with_index の NoMethodError と、NaN を含む Float の配列の min・max は C 相当なので本文で分ける |
| T19 | A | Enumerator の外部イテレータ（next）の端の違い | enumerator-next-live-array, stop-iteration-result-map | 段階51 で見つけた。`next` のあいだに配列を書き換えると、作ったときの要素を返してエラーなしに違う値になる（A）。map の Enumerator の StopIteration#result の違いは C 相当なので本文で分ける |
| T20 | B | ブロックを覚えた chunk の Enumerator と Hash#chunk | chunk-each-eager, hash-chunk-missing | 段階60 で見つけた。`chunk { }.each { }` が先に全部のキーを求めてから区切りを渡し、each の値が区切りの配列になる（キーのブロックに副作用があると順番が違う。B）。Hash#chunk の NoMethodError は C 相当なので本文で分ける |
| T21 | B | 配列を値に渡した `find_index` が、見つからないと TypeError | find-index-array-miss | 段階75 で見つけた1件。見つかれば添字を返し、配列でない値やブロックなら nil を返す |
| T22 | C | 要素が1つの配列の `uniq { ... }` がブロックを呼ぶ | uniq-block-single | 段階77 で見つけた1件。CRuby は要素が1つ以下ならブロックを呼ばずに写しを返す。ブロックに副作用があるときだけ見える違いで、CRuby の実装の都合ともいえるので質問の形がよい |
| T23 | S | Integer と Float が混ざったときの `uniq { ... }` のキーと `delete` の値 | uniq-block-int-float-key, delete-mixed-return | 段階79 で見つけた。`uniq` のブロックの値 1 と 1.0 を同じキーとみなし、エラーなしに要素が減る（S）。`delete` が等しかった要素でなく引数を返すのは B 相当なので本文で分ける。どちらも Integer と Float の混ざった値の比べ方 |
| T24 | S | `chunk`・`chunk_while`・`slice_when` が区切りを先に全部作る | slice-when-eager-raise | 段階80 で見つけた。ブロックが例外を起こすと、CRuby が渡すそれまでの区切りを渡さずに止まる。`break` するとブロックを呼ぶ回数も違う。副作用も例外もないブロックなら結果は同じ |
| T25 | S | ブロックなしの `step` が返す ArithmeticSequence が配列になる | arith-seq-array | 段階81 で見つけた。`each`・`to_a`・`size`・`first(n)`・`last(n)` などの値は同じ。配列との `==` が true、Float の列の `first` が Float、`each_with_index` の値が配列になる（静かに違う）。`begin`・`next` などは NoMethodError |
| T26 | B | `step` の引数の読み方（`to:` なしの `by:`、Float の無限大の終わり、Float の終わりのない列） | step-by-only, step-float-inf-limit, float-step-endless-block | 段階84 で見つけた。step-by-only は`by:` を位置の引数の Hash（終わり）として読んでいるように見える。`to:` と一緒なら動き、キーワード引数なしの終わりのない `step` も動く。例外になるので静かには違わない。step-float-inf-limit は終わりが Float の無限大で受け手と幅が Integer のとき、CRuby が Integer を渡すのに Spinel は Float を渡す（静かに違うが、書き方はまれ）。float-step-endless-block は Float が絡む終わりのない列にブロックを渡すと TypeError（nil を Float にしようとする）か、ブロックを呼ばずに受け手を返す（`1.0.step { ... }`。静かに違う） |
| T27 | C | 別々に作った NaN を Hash のキー・`uniq`・`-` で同じものとみなす | nan-hash-key-by-value | 段階89 で見つけた1件。CRuby は NaN を同一性で比べる（別々に作った NaN は別のキー）。Spinel の Float は同一性を持たないので、意図的な仕様差かもしれない。質問の形がよい |
| T28 | S | Float の Range の端の値と `cover?`・ブロックなしの `each`・`1..2.5` の一部のメソッド | float-range-int-end, float-range-cover-range, float-range-blockless-each, int-float-range-methods | 段階97・98 で見つけた。int-float-range-methods は NoMethodError で止まる（B 相当）。int-end と cover-range はエラーなしに違う値になる（S）。blockless-each は TypeError が早く出るだけ（B 相当）。どれも Float の Range の扱いなので1本にまとめる |
| T29 | S | 端のない Range と終わりが無限大の Range の `size`・`count`・`first(n)`・`last(n)` | range-size-infinity, beginless-range-first, range-last-arg-order | 段階99・100 で見つけた。どちらもエラーなしに違う値になる（S）。range-size-infinity は終わりが Float の無限大のときだけで、終わりのない `1..` は正しい。beginless-range-first は `first`（引数なし）と `min` は RangeError になるのに `first(n)` だけが値を返す。range-last-arg-order（段階100）は負の `n` を空の Range・終わりのない Range より先に ArgumentError にする（B 相当の端の値） |

おすすめの提出順: T1 → T4 → T3（poly-receiver）→ T7 → T2 → T5 → T6 → T11 → 残り。
T1 は再現が3行で、`n.times { n -= 1 }` のような書き方は実際のコードにもありうる。T4 は件数が多いので、1本にまとめると直す側にも原因が見えやすい。

## すべての下書き（76件）

「回帰」は `tests/programs/` の `# spinel-bug:` つきの再現（`make check` の `harness` が、Spinel がまだ違う結果を出すことを確かめる）。
「分類」は `harness/fuzz.rb` の `KNOWN_BUGS` / `COMPILE_BUGS` の id（ランダム差分テストが既知として扱う）。

| 下書き | 束 | 優先度 | 症状 | 回帰 | 分類 |
|---|---|---|---|---|---|
| 2026-11-29-call-argument-evaluation-order | T8 | B | 引数が右から左に評価され、例外の種類が変わる | spinel_bug_call_arg_order | call-args-right-to-left |
| 2026-11-29-constant-divisor-overflow-wraps | T11 | B | 定数の除数が int64 をあふれるとラップする | spinel_bug_const_divisor | const-divisor-wraps |
| 2026-11-30-block-given-in-proc | T2 | S | proc / lambda の中の `block_given?` が常に false | なし | なし |
| 2026-11-30-class-before-definition | T12 | C | 定義前の `C.new` が NameError にならない | なし | なし |
| 2026-11-30-empty-interpolation-crash | T7 | A | `"#{}"` でコンパイラがクラッシュ | spinel_bug_empty_interp | なし |
| 2026-11-30-float-round-literal-digits-negative-zero | T3 | B | 桁数がリテラルのとき `-0.0` の符号を落とす | float_round_neg_zero | なし |
| 2026-11-30-float-round-negative-digits | T3 | C | 負の桁数の `Float#round` が double で丸める | なし | なし |
| 2026-11-30-float-round-poly-receiver | T3 | S | 型が分からない値の `round(n)` が半分切り上げの補正を飛ばす | float_round_poly | なし |
| 2026-11-30-times-receiver-reevaluated | T1 | S | `n.times { n = 1 }` で受け手を読み直す | spinel_bug_times_receiver | なし |
| 2026-11-30-to_i-0d-prefix | T12 | C | `"0d12".to_i` が 0 | なし | なし |
| 2026-12-01-array-sum-float-init | T12 | C | `sum(0.0)` が補正つきで CRuby と違う（仕様差の扱い） | なし | なし |
| 2026-12-01-binop-nil-arg-checked-first | T8 | B | `nil % nil` が NoMethodError でなく TypeError | spinel_bug_binop_nil_arg | binop-nil-arg-checked-first |
| 2026-12-01-blockless-yield-skips-args | T9 | B | ブロックなしの `yield(e)` が `e` を評価しない | spinel_bug_yield_args_skipped | blockless-yield-skips-args |
| 2026-12-01-blockless-yield-untyped | T4 | A | ブロックなしでしか呼ばれないメソッドの yield が C のコンパイルエラー | spinel_bug_blockless_yield | blockless-yield-untyped |
| 2026-12-01-chr-control-inspect | T12 | C | `0.chr.inspect` が UTF-8 の `"\u0000"`（CRuby は `"\x00"`） | なし | なし |
| 2026-12-01-empty-hash-literal-string-key | T6 | A | 空の Hash リテラルのキーが String になり Integer として使えない | empty_hash_literal_key | empty-hash-literal-string-key |
| 2026-12-01-empty-range-inject | T12 | B | 空の Range の `inject`（初期値なし）が nil でなく始点を返す | empty_range_inject | なし |
| 2026-12-01-float-round-15-digits | T3 | C | `round(15)` 以上の桁数で 1 ulp 違う | なし | なし |
| 2026-12-01-hash-fetch-default-lazy | T9 | B | `Hash#fetch` の既定値の引数が、キーがあると評価されない | hash_fetch_default_lazy | hash-fetch-default-lazy |
| 2026-12-01-hash-fetch-nilable-default | T6 | A | nilable の既定値の `Hash#fetch` が C のコンパイルエラー | hash_fetch_nilable_default | hash-fetch-nilable-default |
| 2026-12-01-hash-map-add-key | T10 | B | `Hash#map` の中でキーを足しても RuntimeError にならない | hash_map_add_key | なし |
| 2026-12-01-int-round-digits-overflow | T11 | B | 負の桁数の `ceil`・`floor`・`round` が int64 を超えると違う値 | int_round_digits_big, int_round_digits_overflow | なし |
| 2026-12-01-nested-proc-return | T2 | S | proc の中の proc の `return` が内側だけ抜ける | なし | なし |
| 2026-12-01-proc-arg-yield-poly | T4 | A | proc の中から yield するメソッドを呼ぶと C のコンパイルエラー | proc_arg_yield_poly | proc-arg-yield-poly |
| 2026-12-01-puts-recursive-array | T12 | C | 自分自身を含む配列の `puts` が1段多く出す | spinel_bug_puts_recursive_array | なし |
| 2026-12-01-range-sum-truncated | T11 | B | 2**30 個を超える `Range#sum` が違う値 | range_sum_huge | なし |
| 2026-12-01-select-reject-reread | T10 | B | `reject`・`Hash#select`・`Hash#reject` が値をブロックの後に読む | enum_capture_spinel | なし |
| 2026-12-01-yield-block-return-nilable | T4 | A | nilable の yield の値と、`return` で終わるブロックが C のコンパイルエラー | yield_block_return_nilable | yield-block-return-nilable |
| 2026-12-02-block-param-never-yielded | T4 | A | 一度も呼ばれないブロックの引数を、Integer でも呼ばれるメソッドに渡すと C のコンパイルエラー | block_param_never_yielded | block-param-never-yielded |
| 2026-12-02-hash-literal-value-call-before-key | T8 | B | Hash リテラルで値の呼び出しの最初の引数がキーより先 | spinel_bug_hash_literal_order | hash-literal-value-call-before-key |
| 2026-12-02-neg-proc-call-twice | T8 | B | `-q.call(x)` が呼び出しを2回行う | なし | neg-proc-call-twice |
| 2026-12-02-nested-block-call-arg | T4 | A | `b.call(x / b.call(x))` を2回呼ぶと C のコンパイルエラー | nested_block_call_arg | nested-block-call-arg |
| 2026-12-02-opassign-promoted-index | T5 | A | 昇格する Integer への `x *= a[i]` が C のコンパイルエラー | opassign_promoted_index | opassign-promoted-index |
| 2026-12-02-promoted-int-methods-refused | T5 | A | 昇格しうる Integer の `chr`・`upto`・`downto` をコンパイル拒否 | なし | promoted-int-methods-refused |
| 2026-12-02-range-each-break-endpoints | T8 | B | `break` つきの `(a..b).each` が両端を右から2回評価 | なし | range-each-break-endpoints |
| 2026-12-02-rescue-ivar-reference | T13 | B | `rescue => @ivar` で例外が代入されず nil のまま | spinel_bug_rescue_ivar | なし |
| 2026-12-02-upto-limit-reread | T1 | S | `1.upto(n) { n = 1 }` で回数が変わる | spinel_bug_upto_limit | なし |
| 2026-12-02-yield-break-poly-result | T4 | A | 値つき `break` のブロックがあると別の呼び出しの結果が型なしになり C のコンパイルエラー | yield_break_poly_result | yield-break-poly-result |
| 2026-12-02-integer-eq-comparable-reverse | T14 | C | `1 == obj`（obj は Comparable）が obj の `==` を呼ばない | comparable_spinel_bugs | なし |
| 2026-12-02-comparable-clamp-arity | T14 | C | 引数の数が違う `clamp` が NoMethodError | comparable_spinel_bugs | なし |
| 2026-12-02-enumerable-each-not-stopped | T15 | B | include Enumerable のクラスで break・打ち切り・例外が each を止めない | enumerable_spinel_bugs | なし |
| 2026-12-02-enum-slice-break-value | T15 | B | include Enumerable のクラスの each_slice・each_cons で break の値が捨てられる | enum_more_spinel_bugs | なし |
| 2026-12-02-enum-to-h-message | T15 | C | include Enumerable のクラスの to_h のメッセージが Array#to_h の古い書き方 | enum_more_spinel_bugs, builtin_enum_to_h_message | なし |
| 2026-12-02-hash-each-add-key-kept | T10 | B | Hash#each で新しいキーを足すと RuntimeError のあとにキーが残る | builtin_enum_hash_add_key | なし |
| 2026-12-02-enum-break-value-refused | T16 | A | 組み込みの inject(init)・find_index・any? のブロックの値つき break を断る（sort_by は NoMethodError） | builtin_enum_break_refused, builtin_enum_sort_by_break | なし |
| 2026-12-02-range-to-h-blockless | T12 | C | ブロックなしの Range#to_h が NoMethodError | builtin_enum_range_to_h | なし |
| 2026-12-02-zip-arg-not-copied | T10 | B | Array#zip がブロックの中での引数の配列の書き換えを見る | spinel_bug_zip_arg_copy | なし |
| 2026-12-02-enum-zip-noarg-yields-array | T12 | C | 引数なしの Enumerable#zip が要素でなく1要素の配列を渡す | spinel_bug_enum_zip_noarg | なし |
| 2026-12-03-chunk-while-next-value | T17 | S | chunk_while・slice_when のブロックの条件つきの `next v` の値が使われない | spinel_bug_chunk_while_next | なし |
| 2026-12-03-slice-when-one-param | T17 | C | 引数1つのブロックの slice_when・chunk_while が NoMethodError | spinel_bug_slice_when_one_param | なし |
| 2026-12-03-chunk-special-keys | T18 | S | chunk のブロックの nil・:_separator・:_alone・_ で始まる Symbol をふつうのキーにする | spinel_bug_chunk_keys, spinel_bug_chunk_reserved_key | なし |
| 2026-12-03-enumerator-map-each-with-index | T18 | C | `ary.map.each_with_index { ... }` が NoMethodError | map_with_index_each | なし |
| 2026-12-05-with-index-enumerator-each-value | T18 | S | `ary.map.with_index(off).each { ... }` がブロックの値でなく要素の配列を返す | map_with_index_each | なし |
| 2026-12-03-array-min-nan | T18 | C | NaN を含む Float の配列の min・max が ArgumentError にならない | なし | なし |
| 2026-12-03-enumerator-next-live-array | T19 | A | Array#each の Enumerator の next が、作ったときの配列の要素を返す | spinel_bug_enumerator_next_live_array | なし |
| 2026-12-03-stop-iteration-result-map | T19 | C | map・select の Enumerator の StopIteration#result が要素の配列になる | spinel_bug_stop_iteration_result_map | なし |
| 2026-12-03-chunk-each-eager | T20 | B | ブロックを覚えた chunk・slice_when の Enumerator の each が先に全部の区切りを作り、区切りの配列を返す | spinel_bug_chunk_each_order | なし |
| 2026-12-03-hash-chunk-missing | T20 | C | Hash#chunk が NoMethodError | spinel_bug_hash_chunk | なし |
| 2026-12-03-array-take-while-live | T10 | B | Array#take_while・drop_while がブロックの書き換えを結果に映さず、渡した要素を集める | spinel_bug_array_take_while_live | なし |
| 2026-12-03-find-index-array-miss | T21 | B | 配列を値に渡した `find_index`（Array・Hash）が、見つからないと TypeError | spinel_bug_find_index_array_miss | なし |
| 2026-12-03-uniq-block-single | T22 | C | 要素が1つの配列の `uniq { ... }` がブロックを呼ぶ（CRuby は呼ばない） | spinel_bug_uniq_block_single | なし |
| 2026-12-04-delete-mixed-return | T23 | B | Integer と Float が混ざった配列を引数で受けた `delete` が（Float の配列でも呼ぶと）要素でなく引数を返す | spinel_bug_delete_mixed_return | なし |
| 2026-12-04-uniq-block-int-float-key | T23 | S | `uniq` のブロックの値 1 と 1.0 を同じキーとみなす | spinel_bug_uniq_block_int_float | なし |
| 2026-12-04-slice-when-eager-raise | T24 | S | `slice_when`・`chunk_while`・`chunk` が区切りを先に全部作り、ブロックの例外の前の区切りを渡さない | spinel_bug_slice_when_eager_raise | なし |
| 2026-12-04-arith-seq-array | T25 | S | ブロックなしの `step` が返す ArithmeticSequence が配列になり、配列との `==`・Float の列の `first`・`each_with_index` の値が違う | spinel_bug_arith_seq_array | なし |
| 2026-12-04-step-by-only | T26 | B | `to:` なしの `step(by: s)`（Float の幅や `by: 0` も）が TypeError になる | spinel_bug_step_by_only | なし |
| 2026-12-04-step-float-inf-limit | T26 | B | 終わりが Float の無限大で受け手と幅が Integer の `step` が、Integer でなく Float を渡す | spinel_bug_step_float_inf_limit | なし |
| 2026-12-04-float-step-endless-block | T26 | A | Float が絡む終わりのない `step` にブロックを渡すと TypeError か、ブロックを呼ばずに受け手を返す | spinel_bug_float_step_endless_block | なし |
| 2026-12-05-nan-hash-key-by-value | T27 | C | 別々に作った NaN を Hash のキー・`uniq`・`-` で同じものとみなす | なし | なし |
| 2026-12-05-enum-uniq-reads-first | T10 | B | Hash と include Enumerable のクラスの `uniq { ... }` がブロックを呼ぶ前に要素を全部読み、ブロックの書き換えを見ず、新しいキーでも RuntimeError にならない | uniq_receiver_mut | なし |
| 2026-12-05-float-range-int-end | T28 | S | 始まりが Float で終わりが Integer の Range（`0.5..3`）を変数に入れると、`end`・`last`・`max` が Float になる | spinel_bug_float_range_end | |
| 2026-12-05-float-range-cover-range | T28 | S | `(1.0..2.0).cover?(1.0..1.5)` が false になる（Integer の Range では true） | spinel_bug_float_range_cover_range | |
| 2026-12-05-float-range-blockless-each | T28 | B | 始まりが Float の Range のブロックなしの `each` がその場で TypeError になり、`each_slice(0)` の ArgumentError より先に出る | spinel_bug_float_range_each | |
| 2026-12-05-int-float-range-methods | T28 | B | `(1..2.5).sum { }`・`inject(10) { }`・`sort_by { }` が NoMethodError（`1..3` では動く） | spinel_bug_int_float_range_methods | |
| 2026-12-05-range-size-infinity | T29 | S | 終わりが Float の無限大の Range の `size`・`count` が Infinity でなく Integer になる | spinel_bug_range_size_infinity | |
| 2026-12-05-beginless-range-first | T29 | S | 始まりのない Range の `first(n)` が RangeError にならず、int64 の最小値から数えた配列を返す | spinel_bug_beginless_range_first | |
| 2026-12-05-range-last-arg-order | T29 | B | `Range#last(n)` が空の Range・終わりのない Range でも先に負の `n` を ArgumentError にする | spinel_bug_range_last_arg_order | |
| 2026-12-06-array-reverse-each-shrink | T10 | B | `Array#reverse_each` が、ブロックが縮めた配列の範囲の外の要素（`0` や `nil`）を渡す | spinel_bug_array_reverse_each_shrink | |

## 整理の方針と注意

- 下書きのファイルは、回帰テスト・ファザー・ドキュメントから参照されているので、まとめても消したり名前を変えたりしない。まとめ方はこの一覧だけに書く
- 束の「同根」は、再現コードの形からの見立てで、Spinel のソースで確かめたわけではない。提出前に、束の中の再現コードを1つずつ最小の形で再確認すること
- 優先度は、書き方の自然さと、結果が静かに違うかどうかで決めた。Spinel 側の直しやすさは見ていない
- 新しいバグを下書きにしたら、この一覧に1行足す（足し忘れは `reports-check` が検出する）
