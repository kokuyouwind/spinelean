# オブジェクトを inspect・sort・Hash のキーに使う（2026-12-26）

## 困りごと

ユーザーのクラスのオブジェクトを並べ替える、オブジェクトを含む配列や Hash を文字列にする、オブジェクトを Hash のキーにする、のどれかで
止まる Spinel のテストが約130本あった。意味論は、比べる手順が値だけから決まるときしか並べ替えを読まず、`inspect` は `p` でしか
要素の `inspect` を呼ばなかった。

## 決めたこと

- **並べ替えの手順**: `sort`・`sort!`・`min`・`max`・`minmax`・`<=>` と、そのブロックつきの形は、`<=>` とブロックを決まった順に呼ぶ
  （`sortAnyO`・`pickAnyO`・`arrCmpO`）。比べる途中の出力・書き換え・例外・break もその順に起きる
  - Spinel は、下から幅を倍にしていくマージソート（右の要素を先に取るのは、比べた値が正のときだけ）を自分の C のコードに持つ。
    Spinel モードはその手順を写す
  - CRuby は libc の `qsort_r` を呼ぶので、3つ以上の並べ替えで呼ぶ組と順は環境で変わる。CRuby モードは、2つまでなら手順どおりに呼び、
    3つ以上は、結果が手順によらないとき（どの2つを比べても値が決まり、順序の決まりを満たし、等しいものがないとき）だけ決める。
    ほかは対象外
  - 比べる向きも処理系で違う。CRuby の `xs.min`・`xs.max` は `いまの値 <=> x`、Spinel は `x <=> いまの値`。`xs.minmax` は、CRuby が `max` を先に、
    Spinel が `min` を先に、どちらも `いまの値 <=> x` で比べる（`aryObjMinMaxModeE`・`pickBackO`・`objOrderO` の `minmax`）。
    Spinel は、配列の型が親クラスで、子クラスが `<=>` を定義し直していると CRuby と同じ向きになる。型は値からわからないので、Spinel モードの
    `min`・`max` は、違うクラスのオブジェクトが混ざるとき、どちらの向きでも同じ結果で副作用がないものだけを決める
  - 配列どうしの `<=>` は、1組比べるたびに、両方の配列が比べ始めのままかを確かめる。変わっていたら対象外（CRuby は次の要素を読み直す）
  - 比べた値の読み方は `rb_cmpint` と同じ: nil は ArgumentError、数でなければ `> 0` と `< 0` を呼ぶ
- **文字列とオブジェクトの `<=>`**: `"a" <=> obj` は、`to_str` があればその文字列と比べ、なければ `obj <=> "a"` の符号を逆にする（`strCmpO`）。
  Spinel は、どちらの型も文面から決まらないとき（型の混ざった配列の要素どうしなど）は `obj <=> "a"` を呼ばずに nil を返す。Spinel モードでは、配列の中の
  要素どうしは nil、直接書いた `"a" <=> obj` は対象外にする（`strCmpRevO`）
- **配列と Hash の inspect・to_s・式展開**: 要素の `inspect` を呼ぶ（`nil.%conv("%inspect", v)`）。`harness/ast.rb` は、ファイルに `inspect` を定義した
  クラスがあるときだけ、受け手が配列か Hash かを確かめる形に読む。番地が見えるもの（既定の `Object#inspect`）は対象外のまま。
  既定の表示を使ったかどうかで決め、できた文字列の中身では決めない
- **Enumerator の inspect**: 覚えた受け手・メソッドの名前・引数から作る。`with_index` と `each_with_index` のように、同じ中身で書き方が違うものは、
  印 `@%as` で分ける。CRuby と Spinel で表示が違う形（`cycle(nil)`・`each_with_object` など）は対象外
- **join**: クラス・正規表現・例外のように、`to_s` が値だけから決まるオブジェクトをつなぐ。自作の `to_s` を持つクラスは対象外のまま
- **dig**: 続きの値の `dig` を呼ぶ。Struct と自作の `dig` を混ぜられる
- **Hash のキー**: 作ったオブジェクトをそのままキーや Set の要素に書いたクラスは、`hash` を定義していなければヒープに置く
  （同じ中身でも、別のオブジェクトなら別のキー）
- **Range と Rational**: `(1..2).cover?(3/2r)` は正確に比べる
- **ないメソッドの文の作り方**: `missingMethod` を、`String.endsWith`・`splitOn` でなく文字の並びの計算で書いた。結果は同じで、カーネルが計算できる
  ようになる。`to_str` があるかを尋ねる `"a" <=> obj` を含むプログラムの出力の定理が、これがないと通らない

前から実装だけあった40本分も一緒に入れた: `with_index(nil)`、`each_byte`・`each_codepoint` の Enumerator、`size` が nil になる Enumerator、
比べられない値の `between?`・`clamp`、`chomp(nil)`、`byteslice(範囲)`、非 ASCII の `byteindex`、`raise C, nil`、使わないブロックを渡した String の
メソッド、`Array#sum` と同じ誤差の補い方をする Enumerable の `sum`、バイト列の `dump`・`strip!`、凍結したオブジェクトの `replace`。

## 考えた別の案

- glibc の `qsort_r`（配列が小さければマージソート）を写す: 結果は手元の CRuby と一致するが、定理が libc の版に依存する。musl や macOS では
  成り立たないので、CRuby モードには入れない
- 並べ替えを、比べた結果の表から作る（今までの `%sort_ranked`）: 呼ぶ組が全部の組になるので、`<=>` の出力や例外が実際と違う。
  結果が手順によらないと言うためだけに残した
- いつも配列の `inspect` の要素を確かめる形に読む: 定理の対象の生成物が 200 本以上変わるので、`inspect` を定義したファイルに絞った
- Enumerator の印をメソッドの呼び出しで残す: 「`Enumerator#%as` を定義していない」という前提を、`with_index` の補題すべてに足すことになる。
  ヒープを直接書く内部の変換（`%enumr_as`）にした

## 対象外のまま・写していない違い

- CRuby モードで、比べ方が呼ぶ順による3つ以上の並べ替え
- Spinel の、ブロックつきの `minmax` と `minmax_by` が比べる組（Spinel は要素ごとに min と max の両方と比べ、CRuby は2つずつ組にする）。
  意味論はどちらのモードでも CRuby の組で比べるので、ブロックや `<=>` に副作用があると Spinel と順が違う
- 自作の `to_s` を持つオブジェクトの `join`、`Hash#hash`、`rehash`、proc や例外をキーにして探す形、NaN のキー

## 確かめ方

- `make object-order-check`: 並べ替え・inspect・join・dig・Hash のキーを組み合わせたランダムな例を、CRuby・Spinel・意味論で比べる。CRuby も
  Spinel も、呼んだ順まで比べる。最後まで比べられた例が半分に満たなければ失敗にする。種 1〜3 の 240 件で違いは 0
- Spinel のテスト（この変更の前と後）: 対象外から一致になったものが 126 本、燃料切れから一致になったものが 11 本。一致から減ったものは 0
- 違いが1本見えるようになった: `nested_table_boxed_by_reference.rb` は、Spinel が型の混ざった配列への代入を TypeError にする仕様の差
