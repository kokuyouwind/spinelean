# ユーザーのクラスの inspect と p・puts（2026-12-19）

## 背景

ユーザーが定義したクラスのオブジェクトを `p`・`puts`・`print` に渡すと、前は意味論の対象外だった（`inspect` は予約した名前で、
上書きもできなかった）。CRuby の既定の `Object#inspect` は `#<Foo:0x000055d0c3a1b2c8 @a=1, @b=2>` のようにオブジェクトのアドレスを含み、
実行ごとに変わる。Spinel も同じ形で、アドレスだけが違う。

## 調べたこと

CRuby 4.0.4 と Spinel 2026.10.25 で、次を比べた（tests/programs/user_inspect.rb・inspect_point.rb）。

- 既定の inspect: インスタンス変数は最初に代入した順（値を入れ直しても位置は動かない）、`, ` で区切る。ない場合は `#<Foo:0x…>`
- `inspect` の上書き: `p` は上書きした `inspect` を呼ぶ。配列・Hash・Struct の要素の中のオブジェクトも同じ。既定の inspect の中の
  インスタンス変数の値もそれぞれの `inspect` を使う（入れ子のオブジェクトは上書きした `inspect`）
- `puts obj`・`print obj` は `to_s` の既定 `#<Foo:0x…>`（インスタンス変数は出さない）。`puts [obj, 1]` は要素ごとに同じ
- `p` は引数を全部 inspect してから書くのではなく、1つずつ inspect して書く（`rb_f_p`）。`inspect` の中の `puts` の出力は、その値の行より前に出る
- アドレス以外は Spinel も CRuby と同じだった。違いは、`inspect` が String でない値（`def inspect; 7; end`）を返すと Spinel が落ちること
  （CRuby は返した値に `to_s` を当てて書く。意味論ではこの形は対象外。下書き reports/2026-12-19-inspect-non-string.md）

## 決めたこと

- アドレスは出力にだけ現れる形を意味論に入れ、意味論では固定の `0x0000000000000000`（`objAddrShown`）を書く。差分テストの
  `harness/runners.rb` は CRuby・Spinel・意味論のどの出力でも `#<名前:0x` と16桁の16進数を `0x0000000000000000` に置き換えてから比べる
  （信頼する基盤）。アドレスを値として扱う形（`obj.inspect` の既定の結果を文字列として使う、式展開、`obj.to_s`、`[obj].inspect`）は対象外のまま。
  値にすると、意味論で証明したことが実行ごとに違う文字列について成り立つことになり、比べられないため
- `inspect` を予約した名前から外し、ユーザーのクラスで定義できるようにした（`to_s` は予約のまま）。`p` は内部のメソッド `%inspect`
  （`objIntrospect`）でユーザーの `inspect` を探し、あれば呼ぶ。返した値が ASCII の String（リテラルでも書き換えた String でも、`"ok".b` のようなバイト列の String でも）でなければ対象外
- 既定の inspect の順序を CRuby に合わせるため、インスタンス変数の代入（`setIvar`・`ivarSetO`）は、すでにある名前ならその位置のまま値を
  書き換える（`Env.put`）。組み込みの内部の欄（名前に `%` を含む、例: Enumerator の `@%pos`）は前と同じ `Env.set`（先頭に動かす）で、
  既存の証明を変えずに済ませた（`Env.ivarUpd`）
- `p` は値ごとに文字列を作ってすぐ書く（`pLinesO`）。配列・Hash・Struct・オブジェクトは、要素を1つ表示するたびに中身が変わっていないかを
  確かめ、変わっていたら対象外（`mapShowO` の `keep`）。最後だけ比べると、途中で書き換えて後で戻す `inspect` を見逃すため。
  自分を含む配列・Hash は CRuby と同じ `[...]`・`{...}`
- 全部の値が組み込みの値で inspect がすぐ決まるとき（`inspectTop?` が全部 some）は前と同じ `pO` で、既存の `p` の補題（`pM_*`）はそのまま使える
