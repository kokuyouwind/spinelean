# オブジェクトの表示・`eql?`・Hash のキー・つなぐ形の残りを読む（2027-01-01）

## 困りごと

オブジェクトを表示する・`eql?` で比べる・Hash のキーにする・配列をつなぐ形で、Spinel のテスト 75 本が対象外で止まっていた
（NaN から NaN を探す 3 本は、2026-12-25 に対象外のままにすると決めてある）。1本に複数の理由があり、直し方もばらばらだった。

## 決めたこと

- **入れ子の `eql?` は、ユーザーのメソッドを順に呼ぶ**（`nestEqlO`、`nil.%conv("%nest_eql", a, b)`）: 前からある `eql?` は、自作の `eql?` が何も
  変えないときだけ答えを出す。読む側（`harness/nested_eq.rb` の `mark_eql`）が、`eql?` か `hash` を定義したファイルの `a.eql?(b)` を、受け手が
  Array・Hash・Struct のときだけ新しい呼び出しに分ける
- **`rehash` は組を前から順に入れ直す**（`rehashO`、`%rehash`）: キーの Array などについて覚えていた形は捨てる。同じキーをほかの Hash も
  持つときは、そちらの形まで変わるので対象外
- **呼ばれたことを記録する `hash`・`eql?` は、CRuby と Spinel が同じ回数だけ呼ぶ形に限って読む**（`ownKeySideO`）: CRuby の小さい Hash は 8 組まで
  ただの並びで、空の表で探すときに `hash` を呼ばず、9 組目を足すときに全部のキーの `hash` を呼び直す。この2つと、同じ `hash` のキーが2つ以上
  ある形、組み込みの値と同じ `hash` を返す形（`def hash = "abc".hash` と `"abc"`）は対象外のまま。整数を直に返す `hash` は、組み込みの値の
  `hash` とは違う数なので、`eql?` を呼ばない（`hashApart`。整数どうしは、小さい Hash が比べる下の8ビットも違うときだけ）
- **違う種類のキーは、同じ種類のキーが表になければ「ない」と答える**（`hashOtherKeyO`）: 例外・Time など。Proc は同じ番地のものだけを同じキーに
  する。同じ `proc { }` から2回作った Proc は、CRuby では等しくなることがあるので対象外
- **読む側が作った Enumerator には、CRuby での受け手・名前・引数を持たせる**（`%shown`、`@%shown`）: オブジェクトの Range の `step`・`%`・`each` は、
  書き換えが足したクラスの Enumerator になる。そのまま表示すると足したクラスの名前が出るので、対象外で止めていた
- **`def inspect = super`・`def to_s = super` は、既定の表示を作る**（`%root_inspect`・`%root_to_s`）: 番地を外の入力として受け取るファイルだけ。
  インスタンス変数からほかのオブジェクトに届くものは、自分に戻ることがあるので対象外
- **`ary * "-"` は `join`**: `to_s`・`to_str`・`to_ary` を持つ要素には、`join` と同じ順に尋ねる
- **合わなかったパターンの例外の文は、`p` と同じ表示で作る**: 配列の中のオブジェクトの `inspect` も呼ぶ
- **新しい動きは、対象外だった枝の先か、新しい名前の呼び出しに置く**: 前からある分岐に条件を足したのは、下の
  誤りを直した `ownKeyFind` だけで、補題と定理の主張は変わらない

## 一緒に直した誤り

- `1.step(10, by: 3)` の表示が `(1.step(to: 10, by: 3))` になっていた（正しくは書いたとおりの `(1.step(10, by: 3))`）
- 式展開1つの後で行を折り返し、後ろが空の String のリテラル（`\` で終わる行と `"` だけの行）は、CRuby では式展開した String そのものを返す。
  意味論は新しい String にしていた
- `alias pack z` で作った `pack` を、`Array#pack` として読んでいた（ランダムな組み合わせの検査で見つけた）
- 自作の `to_set` があるプログラムで、Struct などに `to_set(:a, 0)` と引数を渡すと、CRuby の NoMethodError ではなく ArgumentError になっていた。対象外で止める
- クラスの値にキーワードで `new` するとき、後ろで作る Struct・Data の定数を先に読んで NameError になっていた
- 整数を返す `hash` を持つキーと整数などのキーが同じ Hash にあると、意味論は `eql?` に整数を渡していた。`def eql?(o) = n == o.n` は、そこで
  NoMethodError になっていた（CRuby は呼ばない）

- `"ab".rindex(/.*b/m)` は CRuby では nil、意味論は 1 だった。Onigmo は、先頭が `m` のつく `.*` の正規表現を、探し始めの位置（前へ探すときは、
  始めの文字が1バイトならその次の位置も）でしか試さない（regcomp.c の `optimize_node_left` と regexec.c の `begin_position`）。前から探す
  `"ab".index(/(?=b).*b/m)` も nil になる。どの正規表現がそうなるかを `ReNode.lead` で調べ、`rindex`・`byterindex`・`byteindex` はモードごとの
  答えを返す。モードを受け取らない呼び出し（`rpartition`・`index`・`scan` など）は、CRuby と Spinel の答えが違うときだけ対象外で止める
- `Complex(Rational(1, 2), 1.5) / -0.0` の実部は、CRuby では Infinity。Rational の部分を Float で割るときは `fdiv` を呼ぶ

## 考えた別の案

- **自作の `hash`・`eql?` を、いつでも CRuby の表の作り方どおりに呼ぶ**: Spinel の表は作り方が違い、呼ぶ回数も違う。表の中身をモードごとに持つ
  ことになり、Hash の補題を全部直すことになるので見送った
- **Enumerator の表示を、書き換えが足したクラスの `inspect` で作る**: 意味論は受け手の `inspect` の後に `:each` を付けるので、`:step(2)` にできない

## わかっている前提

- 中身を変えた Array などのキーを `rehash` の前に探すと、意味論はいつも「ない」と答える。CRuby の小さい Hash は `hash` の下の8ビットだけを比べて
  から `eql?` を呼ぶので、約 256 回に1回は見つかる（`hash` は起動のたびに変わる）。前からの扱いで、テストと検査ではこの形を使わない

## 残り（どれも対象外で止まる）

- 番地を含む文字列の長さや頭だけを見る形（Proc・Random・乱数の生成器・ソケット）、`chunk`・`slice_when` の Enumerator の表示
- 入れ子のモジュールの中の Struct（`Lib::HasMany`）を配列に入れた表示（#649 の試作とぶつかるので触っていない）
- ほかの Hash から受け取った、自作の `hash` を持つキー、BasicObject を含む `hash`、Set をキーにする Hash の残り
- バイト列の String の `<=>`、自分を含む Hash の `hash`
