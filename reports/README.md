# reports/ — Spinel への報告候補の一覧（段階37 で整理）

ここにあるのは matz/spinel への報告の**下書きだけ**です。未提出で、自動で issue や PR は立てません。提出はユーザーが判断します。
対象は Spinel 2026.10.25 (2814693f6)、比較の基準は CRuby 4.0.4。下書きを、原因が同じとみられるものにまとめ、優先度をつけました。
upstream（matz/spinel の master）で直ったかは `make upstream-check`（`harness/upstream_check.rb`）で調べる。下書きの ```ruby のコードが、固定版で CRuby と違い upstream で一致すれば「直った」。正しい答えが CRuby と違うブロック（Spinel の固定長の Integer の決まりで決まるものなど）は、直前に `<!-- upstream-check expect-stdout:` と `-->` の行で囲んで正しい stdout を書く。
`make check` の `reports-check`（`harness/check_reports.rb`）が、`reports/*.md` の先頭に束と優先度があり、束がこの表にあることを検査します。

## 優先度の付け方

- **S**: CRuby と同じに動くふつうの書き方で、エラーなしに違う結果が出る（気づきにくく、実害が大きい）
- **A**: Spinel のコンパイラがクラッシュする、またはふつうの書き方が C のコンパイルエラーや拒否になる（気づける）
- **B**: 副作用のある引数や端の値など、少し変わった書き方で結果や順番が変わる
- **C**: 端の値・表示の違い、または意図的な仕様差かもしれないもの（報告ではなく質問の形がよい）

## 提出のまとめ方（案）

同じ原因とみられるものは issue 1本にして、再現コードを並べるのがよさそうです。下の「束」が1本の issue の単位で。

| 束 | 優先度 | 題の案 | 一緒にする理由 |
|---|---|---|---|
| T1 | S | ブロックの中で受け手・上限の変数を書き換えると回数が変わる | 同じ形。`n.times { n = 1 }` と `1.upto(n) { n = 1 }`。受け手・上限を毎回読み直す |
| T2 | S | proc の中の `return`・`block_given?` が外側のメソッドの文脈を見失う | どちらも proc / lambda の中で外側のメソッドの文脈を見失う |
| T3 | S | `Float#round` が型の分からない値や特定の桁数で CRuby と違う | `Float#round` の実装の差。poly-receiver は半分切り上げの補正を飛ばす（最も影響が大きい）。残りは端の桁数。poly-receiver だけ先に別 issue にしてもよい |
| T4 | A | yield の結果の型が呼び出しごとに違うとき C がコンパイルエラーになる | どれも「同じメソッドを違う型の呼び出しから使うと yield / b.call の結果の型が決まらず、sp_RbVal と sp_int が混ざる」形（block-param-never-yielded は、呼ばれないブロックの引数の型が決まらない形）。型推論の同じ欠陥の可能性が高い |
| T5 | A | 自動で Bignum に昇格しうる Integer で、op-assign や `chr`・`upto`・`downto` が使えない | どちらも「昇格しうる Integer」の経路が一部のメソッド・代入に対応していない |
| T6 | A | 空のコレクションと nilable の型推論 | どちらも `{}` や nilable の値の型推論で、Integer のはずが String や RbVal になる |
| T7 | A | コンパイラが `"#{}"`（空の埋め込み）でクラッシュする | 1行で再現でき、直し方も小さい。出しやすい |
| T8 | B | 引数・Hash リテラル・Range の端の評価の順番と回数 | 副作用や例外のある式の順番・回数が CRuby と違う。call-argument-evaluation-order と binop-nil-arg-checked-first は同根（C の引数評価順任せ）。neg-proc-call-twice と range-each-break-endpoints の「2回評価」は別の原因の可能性があるので、本文で分けて書く |
| T9 | B | 呼び出しの前に評価されるはずの引数が評価されない | どちらも引数が評価されず、CRuby が出す例外や出力が出ない |
| T10 | B | 反復の最中のコレクションの書き換え | どれも反復中に元のコレクションを書き換えたときの扱い（値の読み直し、新しいキーの追加を検出しない）。段階46 で、Hash#each の RuntimeError のあとにキーが残ることを足した。段階47 で、Array#zip が引数の配列を写さずに読むことを足した。段階68 で、Array#take_while・drop_while がブロックの書き換えを結果に映さないことを足した。段階92 で、Hash と include Enumerable のクラスの `uniq` が要素を先に全部読み、ブロックの書き換えを見ず新しいキーでも RuntimeError にならないことを足した（include Enumerable の形は T15 と同じ原因とみられる）。段階115 で、Array#reverse_each がブロックが縮めた配列の範囲の外を読むことを足した |
| T11 | B | Integer のあふれを検出しない経路 | README の「int64 を超えたら RangeError」に反して、静かにラップ・切り捨てする経路 |
| T12 | C | 小さな違い（質問として出す） | 独立した端の違い。chr-control-inspect と array-sum-float-init は意図的な仕様差かもしれないので、まず質問にする。to_i-0d-prefix と empty-range-inject は直しが小さいので、単独で出してもよい |
| T13 | B | `rescue => @ivar` がインスタンス変数に代入しない | 段階39 で見つけた1件。ローカル変数なら正しく動く |
| T14 | C | ユーザーのクラスの Comparable の端の違い | 段階43 で見つけた2件。どちらも include Comparable したクラスで、ふつうの書き方（2引数の clamp・`obj == 1`）は CRuby と一致する |
| T15 | B | ユーザーのクラスの Enumerable の打ち切り | 段階44 で見つけた。include Enumerable したクラスで、map・select・inject の break、引数なしの any?・all?・none? の打ち切り、min・sum の例外が each を最後まで回してから効く。each に副作用がなければ結果は同じ。段階45 で、each_slice・each_cons の break の値が捨てられることと、to_h のメッセージの違いを足した。段階46 で、to_h のメッセージの違いが組み込みの Range にもあることを確かめた |
| T16 | A | 組み込みのコレクションの Enumerable のブロックの値つき break | 段階46 で見つけた。inject(init)・find_index・any? のブロックの `break v` をコンパイルで断り、いつも break する sort_by は NoMethodError になる |
| T17 | S | chunk_while・slice_when のブロックの扱い | 段階48 で見つけた。条件つきの `next v` の値が使われず、エラーなしに違う区切りになる（S）。引数1つのブロックは実行時の NoMethodError（こちらは C 相当なので本文で分ける） |
| T18 | S | chunk の特別なキーと Enumerator・NaN の端の違い | 段階50 で見つけた。段階103 で、`map.with_index(off)` の Enumerator の `each` がブロックの値を使わない（S）ことを足した。chunk のブロックの nil・:_separator・:_alone をふつうのキーにしてエラーなしに違う区切りになる（S）。map の Enumerator の each_with_index の NoMethodError と、NaN を含む Float の配列の min・max は C 相当なので本文で分ける |
| T19 | A | Enumerator の外部イテレータ（next）の端の違い | 段階51 で見つけた。`next` のあいだに配列を書き換えると、作ったときの要素を返してエラーなしに違う値になる（A）。map の Enumerator の StopIteration#result の違いは C 相当なので本文で分ける |
| T20 | B | ブロックを覚えた chunk の Enumerator と Hash#chunk | 段階60 で見つけた。`chunk { }.each { }` が先に全部のキーを求めてから区切りを渡し、each の値が区切りの配列になる（キーのブロックに副作用があると順番が違う。B）。Hash#chunk の NoMethodError は C 相当なので本文で分ける |
| T21 | B | 配列を値に渡した `find_index` が、見つからないと TypeError | 段階75 で見つけた1件。見つかれば添字を返し、配列でない値やブロックなら nil を返す |
| T22 | C | 要素が1つの配列の `uniq { ... }` がブロックを呼ぶ | 段階77 で見つけた1件。CRuby は要素が1つ以下ならブロックを呼ばずに写しを返す。ブロックに副作用があるときだけ見える違いで、CRuby の実装の都合ともいえるので質問の形がよい |
| T23 | S | Integer と Float が混ざったときの `uniq { ... }` のキーと `delete` の値 | 段階79 で見つけた。`uniq` のブロックの値 1 と 1.0 を同じキーとみなし、エラーなしに要素が減る（S）。`delete` が等しかった要素でなく引数を返すのは B 相当なので本文で分ける。どちらも Integer と Float の混ざった値の比べ方 |
| T24 | S | `chunk`・`chunk_while`・`slice_when` が区切りを先に全部作る | 段階80 で見つけた。ブロックが例外を起こすと、CRuby が渡すそれまでの区切りを渡さずに止まる。`break` するとブロックを呼ぶ回数も違う。副作用も例外もないブロックなら結果は同じ |
| T25 | S | ブロックなしの `step` が返す ArithmeticSequence が配列になる | 段階81 で見つけた。`each`・`to_a`・`size`・`first(n)`・`last(n)` などの値は同じ。配列との `==` が true、Float の列の `first` が Float、`each_with_index` の値が配列になる（静かに違う）。`begin`・`next` などは NoMethodError |
| T26 | B | `step` の引数の読み方（`to:` なしの `by:`、Float の無限大の終わり、Float の終わりのない列） | 段階84 で見つけた。step-by-only は`by:` を位置の引数の Hash（終わり）として読んでいるように見える。`to:` と一緒なら動き、キーワード引数なしの終わりのない `step` も動く。例外になるので静かには違わない。step-float-inf-limit は終わりが Float の無限大で受け手と幅が Integer のとき、CRuby が Integer を渡すのに Spinel は Float を渡す（静かに違うが、書き方はまれ）。float-step-endless-block は Float が絡む終わりのない列にブロックを渡すと TypeError（nil を Float にしようとする）か、ブロックを呼ばずに受け手を返す（`1.0.step { ... }`。静かに違う） |
| T27 | C | 別々に作った NaN を Hash のキー・`uniq`・`-` で同じものとみなす | 段階89 で見つけた1件。CRuby は NaN を同一性で比べる（別々に作った NaN は別のキー）。Spinel の Float は同一性を持たないので、意図的な仕様差かもしれない。質問の形がよい |
| T28 | S | Float の Range の端の値と `cover?`・ブロックなしの `each`・`1..2.5` の一部のメソッド | 段階97・98 で見つけた。int-float-range-methods は NoMethodError で止まる（B 相当）。int-end と cover-range はエラーなしに違う値になる（S）。blockless-each は TypeError が早く出るだけ（B 相当）。どれも Float の Range の扱いなので1本にまとめる |
| T29 | S | 端のない Range と終わりが無限大の Range の `size`・`count`・`first(n)`・`last(n)` | 段階99・100 で見つけた。どちらもエラーなしに違う値になる（S）。range-size-infinity は終わりが Float の無限大のときだけで、終わりのない `1..` は正しい。beginless-range-first は `first`（引数なし）と `min` は RangeError になるのに `first(n)` だけが値を返す。range-last-arg-order（段階100）は負の `n` を空の Range・終わりのない Range より先に ArgumentError にする（B 相当の端の値） |
| T30 | B | String の Range の `min`・`count`・`reverse_each` と、String と Integer の端の例外 | 段階118 で見つけた。ふつうの `each`・`to_a`・`include?`・`cover?`・`when` の範囲は一致する。端を含まない Range の `min` が要素を回して違う値になり、端のない Range の `count`・`reverse_each` と `("a"..1)` が違う例外になる |

おすすめの提出順: T1 → T4 → T3（poly-receiver）→ T7 → T2 → T5 → T6 → T11 → 残り。
T1 は再現が3行で、`n.times { n -= 1 }` のような書き方は実際のコードにもありうる。T4 は件数が多いので、1本にまとめると直す側にも原因が見えやすい。

## 下書きの一覧

下書きごとの束と優先度は、下書きの先頭の `> 束: Tn・優先度: X` の行に書く（ここに1件1行の表を持つと、並べて足す変更がぶつかるため。
docs/decisions/2026-12-06-conflict-free-layout.md）。束ごとの一覧は次で出す。

```
ruby harness/check_reports.rb --list
```

「回帰」は `tests/programs/` の `# spinel-bug:` つきの再現（`make check` の `harness` が、Spinel がまだ違う結果を出すことを確かめる）。
「分類」は `harness/fuzz.rb` の `KNOWN_BUGS` / `COMPILE_BUGS` の id（ランダム差分テストが既知として扱う）。どちらも参照する側から数える。

## 整理の方針と注意

- 下書きのファイルは、回帰テスト・ファザー・ドキュメントから参照されているので、まとめても消したり名前を変えたりしない。まとめ方は束の表と下書きの先頭の行に書く
- 束の「同根」は、再現コードの形からの見立てで、Spinel のソースで確かめたわけではない。提出前に、束の中の再現コードを1つずつ最小の形で再確認すること
- 優先度は、書き方の自然さと、結果が静かに違うかどうかで決めた。Spinel 側の直しやすさは見ていない
- 新しいバグを下書きにしたら、先頭に `> 束: Tn・優先度: X` を書く。新しい束を作るときだけ上の束の表に1行足す（書き忘れは `reports-check` が検出する）
