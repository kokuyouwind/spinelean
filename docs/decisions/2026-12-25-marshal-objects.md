# ふつうのクラスのオブジェクトの `Marshal`（2026-12-25）

## 決めたこと

意味論の `Marshal` は、整数・文字列・配列などの組み込みの値だけを扱う。このファイルで定義したクラス・Struct・Data のオブジェクトを含む
`Marshal.dump`・`Marshal.load` を、spinelean の Ruby で書いた関数（`harness/library_sources/marshal.rb`、CRuby 4.0.4 の marshal.c の
順のとおり）の呼び出しに書き換える。`Eval.lean` と定理の主張は変えない。

- クラスごとに違うところ（名前、オブジェクトの作り方、変数の読み書き、Struct のメンバー）は、ファイルのクラスから関数を作る
- 同じオブジェクトを2回指すところは、2回目からは番号で書く。読むときも同じオブジェクトに戻す。自分を指すオブジェクトも読み書きできる
- 2**62 以上の整数と、整数・Float の桁は、意味論の `Marshal` に1つずつ書かせる（`harness/ast.rb` が読む `__sr_marshal_leaf`・`__sr_marshal_unleaf`）
- 途中で切れたバイト、版の違い、知らないクラスなどの例外は、CRuby と同じクラスと文にする

クラスも、小数・Range・文字列・例外などの書き方もないファイルは、前と同じに意味論の `Marshal` のまま読む（前からある仕様の証明が使うため）。

### インスタンス変数の順

オブジェクトの変数は、値を入れた順に書かれる。`instance_variables` の書き換え（`source_rewrite_ivar_lists.rb`）は、順が文面から決まらない
ときに対象外で止めていた。順が決まらない変数が残るファイルでは、`@a = v` を `@a = __sr_ivar_put(:@a, v)` に替えて、入れた順を控える。
`attr_accessor`・`o.a += 1`・`instance_variable_set` も控える。控えられない書き方があれば、前と同じく対象外で止める。

このとき、`allocate` で作ったオブジェクトの変数の順を、`initialize` の順と取り違える誤りを1つ見つけて直した。

`o` の形で書いた Struct・Data（Spinel の古い版が書いた形）は、CRuby と同じに `dump format error` の例外にする。Spinel は読むので、
`marshal_struct_object_record.rb` は Spinel の期待する出力と違う（`# spinel: not-cruby` の印がある）。

組み込みのクラス（Object など）を開き直したところで変数に入れるファイルは、順を控えない。

## 対象外で止めるもの

- 同じ Float を2回書く形のうち、同じオブジェクトかが Ruby の中の表し方で変わるもの、同じ値の別の Integer・Rational など
- 特異メソッドのあるオブジェクト、UTF-8 と ASCII とバイト列のほかのエンコーディング、定義と数の違う Struct、おかしな名前の変数やクラス

## 書き換えないもの

- `marshal_dump`・`marshal_load`・`_dump`・`_load` を定義したクラス、`remove_instance_variable`・`BasicObject` などがあるファイル
- `Marshal.load(s, proc)`・`Marshal.dump(o, io)`・`freeze: true`
- クラスが 100 個を超えるファイル（クラスごとに関数を足すので、読むのに時間がかかりすぎる）

## 効果

main（dd9f407d）に、先に作った書き換え（docs/decisions/2026-12-25-splat-and-super.md）を載せた木と比べた。
`Marshal` か `instance_variables` を使う 51 本で、CRuby と一致するものが 7 本から 28 本になった。一致でなくなったものはなく、CRuby と違う出力もない。

## 確かめ方

- `harness/marshal_object_check.rb`（`make marshal-object-check`）: ランダムにつないだオブジェクトを書いて読み戻すプログラムを、CRuby・意味論・Spinel で
  比べる。CRuby が書いたバイトを途中で切ったもの・1バイト変えたもの・クラスの名前を変えたものも読む
- `tests/programs/marshal_objects.rb`
