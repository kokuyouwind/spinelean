# ブロックを取る組み込みと、クラスの値に渡すブロック（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-builtin-blocks.md](../../decisions/2026-12-24-builtin-blocks.md)。

## 補題と定理

`lean/SpinelSem/Specs/PriceTags.lean`（`tests/programs/price_tags.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。

- `ready_ok`: トップレベルは `tagged` の定義まで例外なく動き、そのときのメソッド表は `methods`
- `latest_new`: 両方の表にあるキーの値は、`merge` のブロックが返した新しい値になる（どんな値でも）
- `untouched_old`: 新しい表にないキーの値はもとのままで、例外を起こすブロックは動かない（どんな値でも）
- `tagged_tag`: `kind.new(price) { … }` に `Tag` を渡すと、ブロックの値 `[price, :yen]` を持つ札になる（どんな Integer でも）
- `tagged_blank`: `Blank` を渡すと、ブロックは動かず `[:blank]` を持つ札になる（どんな値でも）
- `program_output`: ファイル全体の出力

前提は、`tagged` の定義まで動かした状態から呼ぶことと、呼び出しの深さとくり返しの上限が 9 以上であること。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、使わないブロックを渡した組み込みの呼び出し、`slice_before`・`slice_after`・`Enumerator.produce`、
クラスの値への `new`・クラスの関数の呼び出しに渡すブロック、`Class.new(P) { … }`、既定値とブロックの両方がある `fetch` などに広がった。

## 信頼する基盤

`harness/source_rewrite_unused_blocks.rb`・`harness/source_rewrite_slices.rb`・`harness/source_rewrite_class_values.rb`・`harness/source_rewrite_class_new.rb` と、
`source_rewrite_forms.rb` に足した部分が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- ブロックを捨てる名前の一覧（122 個）が、固定した CRuby でブロックを1度も呼ばないこと。検査のたびに実際に呼んで確かめるが、調べる受け手と引数は代表の値だけ
- 捨てたブロックや変えた受け手の行き先が、ファイルが定義し直したメソッドでないこと
- `kind.new` の `kind` がファイルのクラスのどれでもなければ、対象外で止まること
- `Class.new` を名前のあるクラスに直した後、その名前が表示に出ないこと。出る所は対象外で止める
- `slice_before` などの区切り方と、`Enumerator.produce` の `StopIteration` の扱いが CRuby と同じこと

定理の読み方にも注意が要る。`PriceTags` の定理は、書き換えた後の `__sr_merge` と、クラスで分ける式についての主張で、元の `merge`・`kind.new` と同じであることは、
書き換えの信頼に含まれる。

レビューと全テストの前後の比較で見つかった穴を塞いだ。次の形は、書き換えないか、動いたら対象外で止める。

- `Class.new { … }` の本体が、まだない自分の名前や、代入する定数を読む形。条件の中にあって、本体が定義のほかの文を持つ形。見つからない定数を読む形
- クラスの値に渡すブロックで、`Array` などを継承したクラス、モジュールの中のクラス、まだ定義していないかもしれないクラス
- `break` を ensure の中の `next` などが取り消しうる形
- `merge`・`update` のブロックで、足している Hash を作り直しうる形
- 引数が、`&f` の変数 f を書き換える形。`class` などを定義したファイルの、中身のわからない `&x`
- `pack(buffer: b)` の要素に b 自身がある形
