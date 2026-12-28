# 組み込みのメソッドが、ブロックと lambda に値を渡すときの渡し方（2026-12-28）

## 困りごと

ブロック・Proc・`send` の見直し（docs/decisions/2026-12-27-runtime-calls.md）で、前からあった、CRuby と違う値になる形が約 25 件見つかった。
原因は、大きく次の5つだった。

- **lambda への渡し方**: `[5, 6].each_with_index.select(&->(x, y = 9) { … })` の lambda には、CRuby では `[5, 0]` が1つだけ渡る。
  `select`・`find`・`group_by`・`min_by`・`zip` などは、値を2つ渡す受け手でも配列1つにまとめ、lambda をただの proc のように呼ぶ。
  `map`・`any?`・`inject` などは、2つのまま渡し、数が合わなければ ArgumentError になる。意味論は、この2つを分けていなかった
- **配列の使い回し**: `each_slice`・`each_cons` は、必須の引数のないブロック（`{ |x = 0| … }`）に、毎回同じ配列を渡す
- **Proc の値への問い合わせ**: ブロックを渡さなかった `&b` の `b.lambda?`、`Hash.new(&lambda)` の引数の数、`:m.to_proc.call(o, k: 1)` のキーワード引数
- **`method_missing` に届く名前**: `x += 1`、`inject(:+)`、`|a, b|` で分けて受け取った値の `a - b`、`=~`
- **ブロックつきの `sum`**: 足せない値が途中で出たとき、CRuby はそこで例外にする。意味論は、Float から始めるときと Hash のときに対象外だった

あわせて、`# frozen_string_literal: false` のファイルの `+s`（CRuby は s をそのまま返す）も直した。
印が効いているかは、文面ではなく Prism がリテラルに付ける `mutable?` で見る。

書き換えが足す文は `lambda?`・`arity`・`is_a?`・`raise`・`to_proc`・`parameters` などを呼ぶ。ファイルがこれらを組み込みの値について
定義し直しうるときは、書き換えずに読まないか、対象外で止める（`Literals#changed?`）。

## 決めたこと

- **`sum` は意味論で直す**: 足せない値が配列か Hash なら `+` と同じ TypeError にする（`sumObjErr`）。Float から始める `sum` と Hash の `sum` も、
  配列と同じく、足せない値までで止めてやり直す（`sumStopO`）。`coerce` を持つかもしれないほかのオブジェクトは対象外のまま
- **渡し方は、読む側で直す**: 渡し方の違いは lambda の引数の形だけで決まるので、同じに動くブロックか `to_h.to_h { … }` などの形に書き換える
  （`source_rewrite_block_delivery.rb`・`source_rewrite_proc_values.rb`・`source_rewrite_unfrozen_literals.rb`）。受け手が文面からわからなければ、
  違う値になりうる種類のときだけ対象外で止める印を足す
- **3つの段は、どの読み方でもはじめに使う**（`SourceRewrite::FIRST`）: ほかの段を使わない読み方で通るファイルも、違う値になっていたため。
  段が効きうる文面かを、先に正規表現（`seen?`）で見る

- **自分で定義したメソッドには、Proc をそのまま渡す**（`harness/ast_block_pass.rb`）: Enumerable を取り込んだクラスが `def select(&b)` を持つとき、
  組み込みの `select` と同じ読み方をして、`b` が nil になっていた。見直しで見つけた
- **変数に1度だけ入れた値は、必ず入っているときだけ使う**: `q = :f.to_proc if c` の後の q は nil かもしれない。代入と同じ文の並びの、
  後ろにある文から読むときだけ、文面の値として扱う
- **変数でない式で渡す lambda も調べる**: `&K`・`&@k`・`&made` は、引数と一緒に、書いた順で一時変数に入れてから調べる
- **`return` のある lambda もブロックに直す**: CRuby は、まとめて渡すメソッドの中では lambda の `return` を、ブロックの `return` と同じに扱う
  （外のメソッドから戻る）。tests/programs/block_delivery_forced.rb で確かめている

## 考えた別の案

- 渡し方を意味論の組み込みのメソッドごとに持つ: 渡し方の種類を、約 40 のメソッドと、値を2つ渡す受け手の組ごとに足すことになる。
  ブロックの評価の規則と、その証明も全部書き直しになる
- 違う値になる形を全部対象外で止める: 境界の食い違いは意味論で値を出す方針に合わない

## 効果

テストプログラム集・Spinel のテスト・bootstraptest の約 18,000 本を main と比べて、悪くなったものは 0 本。新しく一致したのは、前から違う値だった
bootstraptest の test_yjit.rb の1本（`+s`）など。受け手16通り・呼び出し45通り・引数の形14通り・渡し方9通りの総当たり
（`harness/block_delivery_check.rb --all`、90,720通り）で、CRuby と違う値になる
ものは 0 通り（渡し方ごとに、対象外で止まるか読めないものが2〜7割ある）。

## 対象外のまま

- 受け手が文面からわからず、値を2つ渡しうるときの lambda（`def f(e, &b) = e.select(&b)` に、受け手も lambda もいろいろ渡す形）
- `Struct#each_pair` と、ブロックなしの `Hash#select` などの Enumerator をさらにつなぐ形
- 足せない値がクラスの値・IO・Proc・自作のオブジェクトの `sum`
- 自分の `to_proc` を定義したファイルで、ないメソッドに `&x` を渡す形
