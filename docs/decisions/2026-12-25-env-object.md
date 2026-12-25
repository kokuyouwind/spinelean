# ENV への代入・削除と、値として渡した ENV を読む（2026-12-25）

## 決めたこと

`Eval.lean` は変えず、書き換えの段 `EnvPass`（`harness/source_rewrite_env.rb`）を足す。`InputPass`（`ENV["X"]`・`ENV.fetch` などを Hash の読み出しにする段、
[2026-12-23-stdin-env.md](2026-12-23-stdin-env.md)）が直せない使い方が1つでもあるファイルで、`ENV` を、spinelean の Ruby で書いたクラス
（`harness/library_sources/env.rb`）のオブジェクトにする。中身は、起動したときの環境変数の Hash に、凍らせた写しで持つ。

`InputPass` だけで読めるファイルの読み方は変わらない。

## 読めるようになった形

- `ENV[k] = v`・`store`・`delete`・`update`・`merge!`・`replace`・`clear`・`shift`・`delete_if`・`keep_if`・`select!`・`reject!`
- `keys`・`values`・`values_at`・`slice`・`except`・`key`・`assoc`・`rassoc`・`invert`・`to_a`・`inspect` と、`each` などブロックを取るもの、`Enumerable` のメソッド
- 引数や変数に入れて渡した `ENV`。`x.class` は `Object`、`to_s` は `"ENV"`
- Hash に変換される所に渡した `ENV`（`h.merge(ENV)`・`Hash(ENV)`・`f(**ENV)`）
- 名前や値が String でないときの TypeError、NUL を含むときの ArgumentError、`ENV.dup`・`ENV.clone`・`ENV.freeze` の TypeError

## 対象外で止めるもの

- 空の名前と `=` を含む名前への代入（CRuby は `Errno::EINVAL`。文は OS による）
- UTF-8 でない名前と値
- `to_str`・`to_hash` を定義したファイルで、String や Hash でないものを渡す形
- ENV にないメソッドの呼び出し（NoMethodError の文にアドレスが出る）。このために、`LacksPass` も ENV を避ける

ENV を値として渡していて、中身のわからない値に `dup`・`freeze`・`respond_to?`・`object_id` などを呼ぶファイルは読まない。
代わりのクラスの答えが CRuby と違うため。

## 罠

- `to_hash` は意味論のクラスに定義できない名前なので、直接の呼び出しは `to_h` に直し、変換される所は `ENV__sr.to_h` を渡す
- `update` は freeze のあるファイルでブロックつきでは読めないので、直接の呼び出しは別の名前にする
- `rassoc` は、しまってある値ではなく引数そのものを返す。`assoc` も同じ
- `update` は、途中の組で例外になっても、それより前の組はもう入っている

## 確かめ方

`make env-check`（`harness/env_check.rb`）。どのプログラムもはじめに `ENV.clear` をし、CRuby・書き換えた後の CRuby・意味論を比べる。
Spinel のテストのうち `ENV` を使っていて読めなかった 89 本では、新しく一致 25、対象外 8、違う出力 0。残りの多くは子プロセスとスレッドも使う。
