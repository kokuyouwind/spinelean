# 組み込みのクラスを開き直す形の残りを読む（2026-12-28）

決定の記録は [docs/decisions/2026-12-28-core-reopen-rest.md](../../decisions/2026-12-28-core-reopen-rest.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読む側だけで、組み込みのクラスへの `prepend`、`==` を定義し直した MatchData に届く `!=`・`===`・`case`、組み込みの値の
インスタンス変数を名前で読み書きする呼び出しなどを読む。

## 信頼する基盤

書き換えの段を2つ足した（`harness/source_rewrite_core_prepends.rb`・`harness/source_rewrite_core_equals.rb`）。信頼する判定のうち、次が増えた。

- 組み込みのクラスに prepend したモジュールのメソッドを、そのクラスの本体の def に写しても、同じ名前の定義がほかになければ同じに動くこと
- `!=` と `Kernel#===` が `==` を呼ぶこと、数の `===` が、知らない値にはその値の `==` を、左右を入れ替えて呼ぶこと
- 捕まえない例外の `message` が、中身を読むだけの文字列なら、標準出力・終了ステータス・例外クラスを変えないこと。上のクラス（StandardError など）の
  `message` を置き換えた形は、表示が変わるので読まない
- 組み込みの値のインスタンス変数を、値ごとの表に入れた順で持てば、`instance_variables` などが同じ答えを返すこと
- `p` などが、文字列でない値を返す `inspect` の答えを `to_s` で文字列にすること
- 組み込みが中で呼ぶ操作の表（`IMPLICIT_CALLERS`）のうち、引数や受け手の書き方から、定義し直したメソッドを呼ばないとわかる形の一覧（`unrelated?`）

確かめているのは `harness/core_reopen_check.rb`（`--kind rest`）と `harness/changed_programs.rb`。

捕まえなかった例外の文面は、`message` を定義し直した組み込みの例外では CRuby と同じにならない（意味論は組み込みの文面を出す）。差分テストが比べるのは
例外クラスまでなので読む。`harness/source_rewrite_check.rb` も、この形だけは文面を比べず、クラスだけを比べる。

キーワード引数の書き換えの誤りを2つ直した（main に前からあった）。

- `Clock.now(**k)` のような def があるファイルで、`Time.now(**h)` にも目印の引数を渡していた（`harness/source_rewrite_keyword_box.rb`）
- クラスの関数の `&b` を先頭の引数に移すとき、`f(0, **h)` の h が空の場合の引数の数を1つ多く数えていて、例外の文面が違った
  （`harness/source_rewrite_class_blocks.rb`）

確かめているのは `harness/keyword_box_check.rb`（組み込みの関数と同じ名前の def の種類を足した）。

書き換えを混ぜる検査で見つかった、main に前からある違う値も6種類直した。

- `def each(&k)` を持つクラスのあるファイルの `for`: 意味論の `for` は yield で呼ぶブロックを渡すので、`&k` が nil になっていた。`for` をブロックつきの
  `each` に書き換え（`harness/source_rewrite_for.rb`）、書き換えないものは読まない。信頼する判定は、`for` の中で代入する変数を先に外で
  `x = x` と置けば、`for` がブロックと違って変数の範囲を作らないことと同じになること
- `<=>`・`each` が上のクラスにあり、`include Comparable`・`include Enumerable` をしたクラスを後で開き直す形: include が抜け、`<` などがないことに
  なっていた（`harness/ast_class_body.rb`）。上のクラスの定義も見る。include より後に、ほかの所で定義するものは、意味論の対象外で止まる
- `def []` を持つクラスのあるファイルで、`$1` などを読むメソッドの中の `s[re]`: 補いの関数の中で `$~` を書いていた。読まない
  （`harness/source_rewrite_operators.rb`）
- 上のクラスがもう入れている private のメソッドのモジュールを、下のクラスでまた include する形の `respond_to?`: 2度目の include は何も起きないのに、
  モジュールの可視性で答えていた（`harness/source_rewrite_respond.rb`）
- Time を継承し、initialize で super を呼ばないクラス: CRuby は値を使うところで TypeError になるが、nil の時刻として動いていた。作ったところで対象外にする
  （`harness/source_rewrite_time_classes.rb`）
- 文字列のキーを渡す Data と、後で `class K` に initialize を足す Data の、足す前の `K.new(**h)`: 足した後の initialize や、Symbol だけのキーとして
  調べていた。読まない（`harness/source_rewrite_data_bases.rb`・`source_rewrite_builtin_keywords.rb`）
