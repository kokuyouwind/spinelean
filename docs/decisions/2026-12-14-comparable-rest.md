# Comparable の残り: clamp(Range) と、ユーザーの `<=>` を使う sort!・min(n)・max(n)・sort_by（2026-12-14）

## 背景

docs/coverage/features.md の Integer の残り（`to_r`・`rationalize`・`quo`・`i`・`to_c`）は、どれも Rational か Complex の値を返す。
意味論の `Value` に新しい種類を足す大きな変更になるので、このスレッドでは扱わない。

Comparable は features.md の表に行がない（Spinel の `builtin_arity.inc` に Comparable の表がない）。試し書きで調べると、
次のものが意味論の対象外だった。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

- `Comparable#clamp` の引数が1つ（Range）の形。Integer・Float・String・ユーザーのクラスのどれも対象外だった
- 要素がユーザーのクラスのオブジェクト（`include Comparable` で `<=>` を定義したものなど）の配列の `sort!`・`min(n)`・`max(n)`
- キーがユーザーのクラスのオブジェクトの `sort_by`（`sort_by!` も同じ道を通る）

## 決めたこと

- **`clamp(range)`**（`clampRangeE`）: CRuby 4.0.4 の compar.c の `cmp_clamp` と同じく、Range の両端を min・max にする。
  終わりのある `...` の Range は ArgumentError「cannot clamp with an exclusive range」（`1...` は終わりがないのでよい）。
  そのあとは引数2つの `clamp` と同じ（`min > max` なら ArgumentError、端がなければ比べない）。
  - Integer・Float: `.range`・`.frange` の端を値に戻して `numClampE` に渡す
  - String: 端が ASCII の String か nil の Range だけ（`strClampEnd`・`strClampE`）。引数2つの String の `clamp` は String の端だけで、
    nil の端はこれまでどおり対象外
  - Range でない引数1つ（CRuby は `rb_range_values` が `begin`・`end` を探してから TypeError）は意味論の対象外
- **配列の道**（`objRouteName`）: 2026-12-08-user-cmp-sort.md の `aryObjSendO` に名前を足した。
  - `sort!`（引数なし）: `Array#%obj_sort!` が `self.replace(self.sort)` を返す。`sort` と同じく `<=>` が副作用のない厳密な全順序のときだけ
  - `min(n)`・`max(n)`（Integer の n）: CRuby の `rb_nmin_run` と同じく n が負なら ArgumentError「negative size (n)」、0 なら `<=>` を
    呼ばずに `[]`。ほかは `sort` した配列（`max` は逆順）の先頭の n 個（`objMinMaxNM`）。`nmin_filter` が `<=>` を呼ぶ組と順は写さないが、
    厳密な全順序なら結果は1つに決まる。n が `LONG_MAX / 4` を超えるもの（CRuby は「too big size」か RangeError）はこれまでどおり対象外
  - `%sort_by`（`sort_by` の本体がキーの配列を渡す内部の名前）: キーが2つ以上でどれもユーザーのクラスのオブジェクトなら、
    キーのすべての組の `%obj_cmp` の表を作り、受け手（値の配列）を `%sort_ranked` でその表の順に並べる（`Array#%obj_sort_by`）。
    CRuby の `sort_by_cmp` もキーの `<=>` を呼ぶ（nil なら ArgumentError）。表が厳密な全順序でなければ対象外なのは `sort` と同じ

## 定理

`ComparableRestLemmas.lean`: `evalSend_int_clamp_range`（`n.clamp(lo..hi)` は `max lo (min n hi)`）、`evalSend_int_clamp_excl`、
`dispatch_array_obj_sort_bang`・`dispatch_array_obj_minmax_n`・`dispatch_array_obj_sort_by`（上の呼び出しが `Array#%obj_*` に渡る）。
`HeapLemmas.lean` の `dispatch_array_cmp` には引数なしの呼び出しであること（`vs = []`、既定値 `by rfl`）を足した。
`RubyMLemmas.lean` の `EnumBuiltin.plain` は、`aryObjSendO` に渡す名前に `sort!`・`%sort_by` を足した（`%sort_by` の instance は消した）。

## Spinel との違い

`tests/programs/comparable_rest.rb` は CRuby・Spinel・意味論で一致する。
引数の型が呼び出しごとに違うメソッド（`def f(x, r) = x.clamp(r)` に Integer と String を渡す）は、Spinel では NoMethodError になる
（引数が1つの型にまとまらないメソッドは Spinel の型推論の範囲の外。テストプログラムでは呼び出しをそれぞれ書いた）。

## 入れなかったもの

- Integer・Float の `to_r`・`rationalize`・`quo`・`i`・`to_c`（Rational・Complex の値が要る）
- ユーザーのクラスのオブジェクトを端にした Range（`a..b`）と、それを使う `clamp`・`include?`・`cover?`（Range の値の種類を増やす変更になる）
- ユーザーのクラスの `clamp(range)`（Range の端が Integer などのときだけ書けるが、`<=>` が相手の種類を見るクラスでしか意味がない）
- 配列の `include?`・`index`・Hash のキーなどで Comparable#== を呼ぶもの（`eqH` はメソッドを呼べない）
