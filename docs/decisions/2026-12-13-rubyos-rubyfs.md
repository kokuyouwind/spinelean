# initialize の中の self のメソッドの呼び出し（2026-12-13）

外部の Ruby のプログラム（Ruby 製の OS のファイルシステム）を spinelean で読んで性質を証明できるかの試しで見つけた意味論の不足。
試しそのもの（そのプログラムの写し・生成した Lean のコード・証明）は、外部のプログラムを spinelean の本体に入れない
というユーザーの判断で、リポジトリから外した。読むために足した文法は docs/decisions/2026-12-13-class-consts-functions.md。

## 何をしたか（`Eval.lean`）

ヒープに置くクラスの `initialize` から自分のメソッド（`plan_layout` など）を呼ぶ書き方は、ふつうの Ruby に多い。
これまでの意味論は initialize の中の `self` を意味論の対象外にしていた（作りかけのオブジェクトをまだ値として持っていなかった
ころの名残り）。ヒープに置くクラスでは、initialize の環境の `ctorKey` がもうオブジェクトの番地 `.ref c a` を持っているので、
`evalSelf` はそれを返すようにした。Data のように値で持つクラス（`ctorKey` が `.ref` でない）は、これまでどおり対象外。

## 確かめたこと

`tests/programs/init_self_call.rb`（initialize から呼んだメソッドがインスタンス変数を読み書きし、initialize の続きがその値を見る）で、
CRuby・Spinel・意味論が一致する。

## わかったこと

試しでは、ヒープの上の配列とインスタンス変数を書き換える while（空きブロックの数え直し）の性質まで、既存の補題
（`whileM_inv_eq`・`ivarO_ref`・`arr_set_run` など）で証明できた。外部のプログラムを広く読むには、ハードウェアを触る組み込みの
呼び出し、他のモジュールの定数 `A::B`、配列・Hash の `freeze`、ASCII でない文字列、キーワード引数、正規表現が足りない。
