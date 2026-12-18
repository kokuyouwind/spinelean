# rationalize(eps)・Hash#default=・default_proc = nil・Enumerator#inspect（2026-12-17）

対応状況の「未」「一部」のうち、String・Struct・Regexp・Comparable の外で、意味論の根っこを大きく変えずに CRuby と同じにできるものを足す。

## 決めたこと

- `Float#rationalize(eps)`・`Rational#rationalize(eps)`・`Integer#rationalize(eps)` を読む（ast.rb は引数0個か1個の `rationalize`）
  - Float は CRuby の `rb_flt_rationalize_with_prec` を写した。eps を `|eps|` にし、受け手の絶対値 `x` から両端 `x - e`・`x + e` を
    Float で求める（Integer・Rational の eps も Float にしてから引く。CRuby の `f_sub`／`f_add` が Float と Integer・Rational の
    演算を Float でするのと同じ）。両端が同じなら Float の `to_r`。違えば両端の間の最も簡単な分数（`FloatRat.simplestF`。CRuby の
    `nurat_rationalize_internal` と同じく、Float の両端のまま連分数を求め、`1.0 / (b - k)` も Float で計算する）。符号はあとで戻す
  - 両端が有限でないとき（NaN・無限大の eps、`ceil` が Float の外に出るとき）は FloatDomainError
  - Rational は `nurat_rationalize`。eps が Integer・Rational なら両端は正確な分数（`FloatRat.simplest`）、Float なら両端は Float
    （`intFdivDouble` で受け手を Float にしたもの）。両端が同じなら受け手そのもの
  - Integer は eps によらず `Rational(n, 1)`（CRuby の `integer_rationalize` も引数を見ない）
  - eps が数でないとき（`abs` を呼び出す）は意味論の対象外。だから ast.rb の RECEIVER_SENDS には入れない
  - Spinel モードは、結果の分子・分母が int64 に入るときだけ値を出す（`floatRatResult`）。連分数が 4000 段で終わらないときは対象外
- Hash の `default=`（既定値を書き換え、引数を返す。String は対象外: 呼び出しの前に書き換えできる String が中身の `.str` にされるので、渡した参照を持てない）と `default_proc=`（nil だけ。既定のブロックを持たない意味論では既定値を nil にする。
  CRuby も `default_proc = nil` で既定値を消す）。nil でない値は意味論の対象外
- Enumerator の `inspect`（`p` で出す形も）: `#<Enumerator: 受け手の inspect:メソッド名(引数の inspect)>`。ヒープの Enumerator が持つ
  `@%recv`・`@%meth`・`@%arg` から作る（`enumrShow?`）。CRuby と同じ文字列になることを確かめたメソッドだけを表に並べ
  （Array・Range・Hash の each・map・select など、each_slice(n)・each_cons(n)・combination(n) など、Integer の times・upto・downto、
  String の each_char）、ほかの Enumerator（`with_index` など内部の名前を持つもの）の inspect は意味論の対象外。
  自分を含む Enumerator も対象外

## 見送ったもの

- Array・Hash を Hash のキーにすること（Hash の group_by・tally・uniq のブロックなどが開く）: `hashKeyOk` の根っこを変える必要がある
- `Hash.new { }`（既定のブロック）: ヒープの Hash に Proc を持たせる変更が要る
- `Float#i`・`to_c`: Spinel の Float の部分を持つ Complex は Spinel モードで対象外にしているうえ、Complex は別のスレッドが触っている
- `sort { |v| v }` のような一貫しない比べ方: CRuby の並べ方（クイックソートの手順）に依る

## 確かめたこと

- tests/programs/rationalize_eps.rb・hash_default_set.rb・enumerator_inspect.rb が CRuby・Spinel・意味論（両モード）で一致
- rationalize(eps) を Float・Rational・Integer の受け手と Integer・Float・Rational の eps でランダムに 7000 式（種 1〜4）作り、
  CRuby と意味論（CRuby モード）を比べた。対象の内側の 6343 式はすべて一致。対象外は Float の受け手に Bignum の eps を渡したものだけ

## Spinel との差

Spinel バグ報告の下書き（非公開）に3件足した: rationalize-eps（新しい束 T63・S。`1.5.rationalize(10)` が `(0/1)`、eps が 0 の
RangeError・SystemStackError、無限大・NaN の eps）、hash-default-proc-nil（T12・C）、enumerator-inspect（T12・C。filter_map・
flat_map を each と出す、each_with_object と Range の map が受け手を配列にしてから出す）。
