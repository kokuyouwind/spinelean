# 呼び先が決まらないキーワード引数・Data の `**h`・クラスの関数の `&b`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-keyword-box.md](../../decisions/2026-12-24-keyword-box.md)。

## 補題と定理

`lean/SpinelSem/Specs/ParcelFee.lean`（`tests/programs/parcel_fee.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。
受け取るキーワードが違う2つのクラスの `parts` を、どちらか決まらないまま呼ぶプログラム。どんな Integer でも成り立つ。

- `ready_ok`: トップレベルは `try` の定義まで例外なく動き、そのときのメソッド表は `methods`
- `quote_weight`・`express_weight`: `ByWeight` に届けば、省いた `rate:` は 3、渡した `rate:` と `base:` は、書いた順によらず同じ名前の引数に入る
- `quote_flat`: 同じ呼び出しが `Flat` に届けば、`base:` だけを受け取る
- `express_flat`: `Flat` にない `rate:` を渡すと、`unknown keyword: :rate` の ArgumentError
- `express_agrees`: 既定値と同じ 3 を渡した `express` と、省いた `quote` は、同じ内訳を返す
- `program_output`: ファイル全体の出力

前提は、`try` の定義まで動かした状態から呼ぶことと、呼び出しの深さとくり返しの上限が 9 以上であること。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、呼び先が文面から決まらないキーワード引数、Data の `new(**h)`・`with(**h)` と文字列のキー、同じ名前の
インスタンスメソッドがあるクラスの関数の `&b`、`pack(buffer:)` に広がった。

## 信頼する基盤

`harness/source_rewrite_keyword_box.rb`・`harness/source_rewrite_data_splat.rb`・`harness/source_rewrite_class_blocks.rb` と、
`source_rewrite_params.rb`・`source_rewrite_pack.rb`・`library_sources/pack.rb` に足した部分が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- キーワードを分ける関数が、CRuby と同じ順で数とキーワードを確かめ、同じメッセージの例外にすること
- 書き換えた名前の def と、それを呼ぶ所を、ファイルの文面から漏れなく数えること（`yield`・`call`・`super`・`send` などに渡すキーワードを含む）
- 受け手が組み込みの値のときに、キーワードを Hash で渡しても同じに動く名前の一覧
- クラスの関数の名前を変えても、受け手がクラスだとわかる呼び出しの行き先が変わらないこと。わからない呼び出しは対象外で止まる
- 引数を調べて起きる例外が、メソッドの本体の `rescue`・`ensure` に届かないこと（調べる文を、本体を包む `begin` の外に置く。`tests/programs/keyword_check_order.rb`）

定理の読み方にも注意が要る。`ParcelFee` の定理は、書き換えた後の、目印のオブジェクトを受け取る `parts` についての主張で、元のキーワード引数と同じであることは、
書き換え（`KeywordBoxPass`）の信頼に含まれる。
