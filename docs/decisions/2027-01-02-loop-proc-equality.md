# くり返しの中で作った Proc の `==` と、Hash の端の `clamp`（2027-01-02）

CRuby と違う値になっていた2つの形を直した。どちらも前からあったもの。

## Proc の `==`

CRuby の `Proc#==`（`rb_proc_eq`）は、同じ場所に書いた `proc { }` を、同じ環境で動かして作ったものどうしを等しいとする。環境はメソッドや
ブロックの呼び出しごとに新しいので、別のオブジェクトなのに等しくなるのは、同じ呼び出しの中のくり返し（`while`・`until`・`retry`・`redo`）で作ったときだけ。
意味論は番地だけを見て、いつも等しくないとしていた。Spinel は、CRuby と違って等しくないとする。

- 読む側（`harness/repeated_procs.rb`）が、そうなりうる `proc { }` に、とらえる変数 `%here<番号>` を1つ足す。番号は書いた場所ごとに違う
- とらえた変数のセルは呼び出しごとに1つなので、名前とセルの番地が同じなら、場所も環境も同じ。意味論の `procTwin` がこれを見る。
  ブロックの中のものは、ブロックの呼び出しごとに新しい変数にする
- `==`・`!=`・`eql?` と、`==` で比べる配列・Hash・Struct・`include?`・`index` などに効く。CRuby のモードだけ
- くり返しの外の `proc { }` の読み方は変わらない。定理の対象の生成物（`FromRuby/`）も1つも変わらなかった

**選ばなかった案**: 構成子 `procLit` に場所の番号を足すと、場所は見分けられるが、環境が同じかは別に持つ必要があり、`procLit` を使う補題も全部変わる。

Proc の `hash`・Hash のキー・`uniq`・`-` は、いままでどおり対象外で止まる。クラスの表を使う読み方の Proc の `==` も対象外のまま。

## Hash の端の `clamp`

`3.clamp({ b: 3 }, -1)` は、CRuby では ArgumentError「comparison of Hash with -1 failed」。意味論は `Hash#<` の引数の例外の表を見て、TypeError にしていた。
端どうしの比較は `<=>` なので、Hash と、違う種類の組み込みの値なら ArgumentError にした。

総当たりで比べて、ほかに1つ見つけた。`3.clamp(1/2r, Complex(1, 0))` は、CRuby では虚部が 0 の Complex と比べられるが、意味論は例外にしていた。対象外で止める。

## 確かめたこと

- `harness/proc_equality_check.rb`（`make proc-equality-check`）: くり返しとブロックを入れ子にして作った Proc を総当たりで比べる。種4つの 1,700 本で違い0
- `clamp`: 受け手4種類と端20種類の組 1,600 通りのうち 800 通りで、違い0（346 通りは対象外）
- `tests/programs/proc_loop_equality.rb`
