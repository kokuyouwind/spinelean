# ものの同一性・`frozen?`・`encoding`・入れ子の `==`（2026-12-27）

## 困りごと

Spinel のテストのうち 179 本が、同じオブジェクトかどうか、凍結しているか、encoding が何かを意味論が決められず、対象外で止まっていた。
意味論の組み込みのメソッドは、String を番地のない値で返す。例外も番地のない値。要素に自作の `==` があるオブジェクトを含む配列どうしの `==` も、
番地のない値どうしの比較になる所で止まっていた。

## 決めたこと

- **凍結した String の表**: CRuby と Spinel は、中身の同じ凍結した String（`"a".freeze`・`-s`・凍結したリテラル）を1つにする。意味論は、表の行を
  ヒープに置く（`internO`。名前は `%fstr <中身>` で、Ruby の定数とぶつからない）。表に入るかが決まらない String には印を置き
  （`unsureO`）、中身の等しい凍結した String との `equal?` だけを対象外にする
- **組み込みのメソッドが返す String の性質**: 新しい String か、いつも同じ String か、凍結しているかを、受け手のクラスとメソッドの名前の表
  （`strMade`）で決める。`:a.to_s` が Spinel では凍結しているなどの違いは、モードで分ける。読む側は、同一性か凍結が見えうる位置だけを包む
- **例外の番号**: `equal?` を書くプログラムでは、例外を作ったところと捕まえたところで番号をつける（`harness/exception_identity.rb`）。
  番号なしで `raise` した値には「決まらない」印を置くので、同じ例外に別々の番号がつくことはない。`e.exception("m")` は新しい例外なので番号だけを外す（`cause` は残る）
- **入れ子の `==`**: 自作の `==` があるプログラムで、`==`・`===`・`include?`・`index`・`delete`・`assoc`・`rassoc`・`key`・`any?(v)` などを
  `nil.%conv("%nest_eq", …)`・`%nest_find` に読む（`harness/nested_eq.rb`）。配列・Hash・Struct の中を順にたどり、要素が同じオブジェクトなら
  `==` を呼ばず、違えば `==` を呼ぶ。いちばん外側の `a == a` は、CRuby と同じく `==` を呼ぶ。比べる途中で中身が変わったら対象外
- **`Hash#rassoc` の向き**: CRuby は `x == 値`、Spinel は `値 == x`。モードで分ける
- **`frozen?`**: 凍結できない（意味論が `freeze` を対象外にする）Proc・Method・Enumerator・Mutex・Queue・例外は、いつも偽。MatchData は、
  何も凍結しないプログラムでだけ偽と答える
- **`encoding`**: Spinel は US-ASCII を持たないので、ASCII だけの String の `encoding` も UTF-8 と答える。ASCII-8BIT の String を、意味論が
  バイト列でなく値で持ちうるプログラム（`binary_text?`）では、対象外のまま
- **比べる途中の書き換え**: `==` が比べている配列・Hash・Struct を書き換えたら、結果が偽でも対象外で止める（CRuby の Hash は、途中でキーを足すと
  RuntimeError）。`assoc`・`rassoc` は、中の配列を比べる直前に読む。`==` が書き換えた後に例外を投げたときは止めない。比べるのはそこで終わり、
  書き換えた中身の続きを読まないので、CRuby・Spinel と同じ値になる（tests/programs/nested_equality_raises.rb）
- **Set の `select!`・`map!` など**: CRuby はブロックを呼ぶたびに消し、Spinel は全部呼んだ後にまとめて消す（`setDelIfE`・`setMapBangE`）。途中の Set は、
  ブロックの中からと、ブロックが例外を投げた後に見える。ブロックが受け手を凍結したら、Spinel は最後に FrozenError、CRuby はそのまま消す（docs/decisions/2026-12-27-set-frozen-midway.md）。
  ブロックか引数の `each` が受け手を Hash のキーにした後の書き換えも、対象外で止める（tests/programs/set_block_order.rb）
- **`Array#delete` の途中の並び**: CRuby と Spinel は、比べながら残す要素を前に詰める。途中の並びは `==` の中からと、`==` が例外を投げた後に見えるので、
  意味論も1つずつ詰める（`arrDeleteRun`）。凍結した配列は、はじめて書き込むときに FrozenError（tests/programs/array_delete_order.rb）
- **Set に渡した Enumerable**: `each` が受け手を書き換えても値が合うように、CRuby と Spinel の手順をそのまま書く。`|`・`-`・`^` は先に受け手の写しを作る。
  CRuby は `each_entry` が渡すたびに足し引きし、Spinel（set.rb の `Set.elements`）は `each` の値を全部集めてから足し引きする。Spinel の `^` は
  `each` を2回呼ぶ。Spinel の `Set & Set` は引数の順。`each` が受け手を凍結した後の足し引きは、
  docs/decisions/2026-12-27-set-frozen-midway.md のとおり。受け手の `each` の途中で足す形は対象外で止める。
  Spinel は `yield a, b` の1つ目だけを使うので、Set のあるファイルでは `yield a, b` を `yield([a, b])` に読み替えない（読めないまま）
- **`+:a.to_s`**: CRuby の `Symbol#to_s` は、書き換えていないあいだの `+s` が写しを返す（凍結はしていない）。`+x` を書くプログラムでは、
  CRuby モードのこの String を同一性の決まらない値にする（`%made_plus`）。`equal?` や `<<` は対象外で止まる
- **Method の `==`**: 受け手が同じオブジェクトかで決まる。受け手の String も同じ表と番号で比べる
- **値オブジェクトを比べるプログラム**: `==` を定義していないクラスのオブジェクトを比べうるプログラムは、クラスをヒープに置いて読み直す

## 直した誤り

`Enumerable` を include したオブジェクトを Set の `|`・`&`・`-`・`^`・`merge`・`subtract`・`intersect?`・`disjoint?` などに渡すと、意味論は
ArgumentError にしていた。CRuby と Spinel は要素を足す。`to_a`・`each_entry`・`find` を使って同じ順に動くようにし、Hash と Struct の引数も読む。

## 考えた別の案

- 組み込みのメソッドが返す String を全部ヒープに置く: 既にある補題のほとんどが、値の String を返す形で書いてある。見える位置だけ包めば変えずに済む
- 例外をヒープに置く: 例外の補題が全部変わる。`equal?` を書くプログラムだけが番号を持てばよい
- 入れ子の `==` を、評価器の `eqH` に直接入れる: `eqH` は値を返す関数で、メソッドを呼べない。呼ぶ形にすると `binopO` を開く証明が全部変わる

## 対象外のまま

- NaN を同一性で比べる形（2026-12-25 に対象外と決めた）
- 書き換えのない String を `String.new`・`readpartial`・Marshal で作ったときの encoding
- `compare_by_identity` の Hash と Set のキー、`ENV` の String、Regexp の同一性、Proc・Mutex の `freeze`、Complex の `==`
- 自作の `==` を使う `Hash#<=`・`Array#-`
- 比べたり探したりする途中で、中身を書き換える形。Set に渡した `each` が、その Set を書き換える形

## 確かめ方

- `make object-identity-check`: 6種類（組み込みが返す String・例外・入れ子の `==`・encoding・配列を探すメソッドの途中の `==`・Set の演算）のランダムなプログラムを CRuby・Spinel・意味論で比べる
- tests/programs の made_string_identity・nested_own_equality・set_enumerable_args・method_receiver_identity・same_labels
