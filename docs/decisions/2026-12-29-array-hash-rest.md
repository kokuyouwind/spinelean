# Array と Hash の残りの形（2026-12-29）

## 困りごと

Spinel のテストのうち 82 本が、Array か Hash のメソッドの、意味論にない形だけで止まっていた。ほかの理由も持つ近くのテストを入れると 126 本ある。
理由は1〜数本ずつに分かれ、大きくは次の6つだった。

- **引数の型**: `[1, 2].concat(3)`・`a.first("x")`・`a[nil]`・`a / 2` のような、TypeError・ArgumentError・NoMethodError になる形
- **凍結した配列**: 引数も誤っているとき、FrozenError と引数の例外のどちらが先か
- **`Array.new(n)`**: n が動かすまで決まらない形
- **`==` が受け手を書き換える検索**: `index`・`delete`・`assoc` などが呼ぶ自作の `==` が、探している配列を変える形
- **`zip` の相手**: Range・Hash・Enumerator・`each` を持つオブジェクト、3つ以上の引数、ブロック
- **ブロックの組**: `fetch(i) { }`・`product(ys) { }`・`inject(初期値, :op) { }`・Hash の `each_pair`・`each_key` などの Enumerator

## 決めたこと

- **引数の例外は、CRuby から作った表（`ArgErrorData.lean`）を引く**: 表にないクラス（自作のクラスのオブジェクト、Set、Rational など）は、型の変換の
  規則に当たるときだけ、クラスの名前を入れた TypeError にする。`to_int`・`to_ary` を持つオブジェクトは、読む側が先に変換する
  （docs/decisions/2026-12-29-implicit-names.md）ので、ここには来ない
- **位置の引数では、表にないクラスの値を対象外にする**: CRuby の `a[x]` は、x が `begin`・`end`・`exclude_end?` を持てば Range とみなす
  （`rb_range_values`）。MatchData は `begin` と `end` を持つので、CRuby の例外は TypeError ではなく ArgumentError になる
- **Enumerator が引数の例外は対象外にする**: `1.step(3)` などの本当のクラスは `Enumerator::ArithmeticSequence` で、例外の文も変わる
- **凍結と引数の例外の順は、メソッドごとの表にする**（`frozenArgsFirst`・`frozenCountLate`）: CRuby 4.0.4 で総当たりして決めた。`fill` は、引数の変換、
  凍結、長さの上限の順に調べるので、ブロックつきも同じ順にした（前は、いつも凍結が先だった）
- **`==` の途中で配列が変わったら、残りは1つずつ配列を読み直して比べる**（`arrLiveRun`・`arrLiveAssoc`・`arrLiveDelete`）: 変わらない間の計算は
  前の定義のままにする。補題の形と、これまでの証明をそのまま使える。終わらない検索は対象外で止める
- **`zip` は CRuby の `take_items` の順に相手を読む**: 配列への変換、`each` の順に試し、Enumerator と Hash は値の渡し方が違うので分ける。
  `each` を持つが Enumerable でないオブジェクトは対象外
- **`Array.new(x)` は、動かすときに x で決める**（`%array_new`）: 整数なら長さ、配列なら写し、ほかは TypeError

## 考えた別の案

- 検索をはじめから「1つずつ読み直す」形だけにする: 定義は短くなるが、`include?`・`index` などの補題と、それを使う仕様の証明を全部書き直すことになる
- 引数の型の検査を読む側の書き換えにする: 型は動かすまで決まらない。書き換えた文面に検査を足すと、証明の対象のコードが元と離れる

## 一緒に直した誤り

どれも前から main にあった違う値。

- `/l+/.match(nil, 2**70)`・`match?` は、対象の文字列を見る前に RangeError になる。意味論は nil・false・TypeError を返していた（全体チェックで見つかった）
- 範囲やオブジェクトを `Marshal.dump` に渡すファイルで、`u = +s` が s の写しにならなかった。書き換えがリテラルを `+"…"` にしていたため。
  `+s` のあるファイルでは、リテラルをそのままにする（混ぜ合わせの検査で見つかった）
- `[1, 2, 3].combination(2.5)`・`repeated_combination(2r)` の Enumerator を表示すると、整数にした後の引数が出ていた。元の引数を覚えるようにした
  （新しい `array-hash-rest-check` で見つかった。Spinel は整数にした値を出す）

## 残り

126 本のうち 67 本が一致した。58 本は対象外で止まり、1 本は計算の量の上限で止まる。違う値はない。残りの理由は多くて5本ずつ。

- 配列かどうかわからない値の `sample`・`shuffle`（5本）、名前の決まらない `send` にキーワード引数を渡す形（4本）、`*x` の後の引数が配列を変える形（3本）、
  変換のメソッドを持つオブジェクトを凍結した配列に渡す形（3本）
- ブロックなしの `bsearch`・`chunk`・`lazy`・`chain`・`sort_by`・`find`・`select` が作る Enumerator（7本）
- 同じ配列や Hash を Hash の2つのキーにする形（2本）、キーを変えた後の `rehash`（2本）、`transform_values!` のブロックがいまのキーを消す形（2本）、
  `Hash#each` の途中の `Fiber.yield`（2本）、Hash の `next` を使う Enumerator（2本）
- 1本ずつ: `Hash#<=>`・`Hash#default=` に String・`default_proc=`・`compare_by_identity`・`rfind(ifnone)`・`to_enum(自作のメソッド)`・
  ブロックつきの `merge` に2つの Hash・Hash の `chunk_while`・組み込みを開き直したときの `is_a?`・`respond_to?` など
