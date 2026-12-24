# respond_to?・super・クラス自身のインスタンス変数（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-respond-to.md](../../decisions/2026-12-24-respond-to.md)。

## 補題と定理

`lean/SpinelSem/Specs/DuckCost.lean`（`tests/programs/duck_cost.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。

- `ready_ok`: トップレベルはメソッドの定義まで例外なく動き、そのときのメソッド表は `methods`
- `card_cost_price`: `cost` を持つ `Card` の値段は、作るときに渡した値になる（どんな値でも）
- `gift_cost_zero`: `cost` を持たない `Gift` は 0 になり、NoMethodError は起きない
- `cost_of_int`: どんな Integer も 0 になる
- `margin_hidden`・`margin_shown`: private の `margin` は、2つめの引数が false なら見えず、true なら見える（どんな値段でも）
- `program_output`: ファイル全体の出力

前提は、メソッドの定義まで動かした状態から呼ぶことと、呼び出しの深さとくり返しの上限が 9 以上であること。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、2つめの引数のある `respond_to?`、クラスとモジュールへの `respond_to?`、自作の `respond_to?`・
`respond_to_missing?`、`initialize` の中の `super` の値と引数、トップレベルの `super`、`Object.new` の値の `class`、
クラス自身への `instance_variable_get` などに広がった。

## 信頼する基盤

`harness/source_rewrite_respond.rb`・`harness/respond_names.rb` と、`source_rewrite_super.rb`・`source_rewrite_reflection.rb`・
`source_rewrite_values.rb`・`source_rewrite_modules.rb` に足した部分が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- クラスごとのメソッドの一覧が、ファイルの文面から読んだとおりであること。途中でメソッドを足したり消したりする書き方があれば書き換えない
- 組み込みのクラスの表（`respond_names.rb`）が固定した CRuby と同じこと。`tables-check` が毎回作り直して比べる
- `Object.new` の値に付けた内部のクラスの名前が、表示に出ないこと。出うる所は `Object` に直すか、対象外で止める
- 値がクラスかどうかを、`o.class == Class` とクラスの名前で見分けられること。同じ名前のクラスが2つあるファイルは書き換えない

定理の読み方にも注意が要る。`DuckCost` の定理は、`item.respond_to?(:cost)` を `__sr_responds(item, :cost)` に直した後のコードについての主張で、
この2つが同じ答えを返すことは、書き換えの信頼に含まれる。
