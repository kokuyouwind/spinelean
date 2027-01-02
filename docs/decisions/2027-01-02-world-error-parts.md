# クラスの表の読み方で、例外の `receiver` などと Method の値に答える（2027-01-02）

クラスの表を使う読み方（[2027-01-01-class-world-reader.md](2027-01-01-class-world-reader.md)）で、途中で対象外に止まっていた Spinel のテスト
2,545 本の理由を数え、多かった3つの題材を意味論に入れた。最後まで動いて CRuby と同じになるテストが約220本増えた。違う値は 0。

## 例外の `name`・`receiver`・`args`・`key`

表のメソッド探しが起こす NameError・NoMethodError に、印 `%miss`（名前・受け手・引数の配列）を持たせた。例外の3つ目の値に置くので、`Error` の形は
変わらない。`args` の配列は例外を起こすときに1つ作るので、`e.args` は何度尋ねても同じ配列になる。`Hash#fetch` の KeyError には、受け手とキーを持たせる。

- プログラムが作る `NameError.new(文, 名前, receiver:)`・`NoMethodError.new(文, 名前, 引数, receiver:)`・`KeyError.new(文, receiver:, key:)`・
  `FrozenError.new(文, receiver:)` も読む。渡していないものを尋ねたときの ArgumentError も同じ
- 組み込みのメソッドの中で起きた例外は、受け手がわからないので、尋ねたら今までどおり対象外で止まる
- String で渡した名前（`send("foo")` など）の `name` は、プログラムのどこかで `:foo` になっていれば Symbol、なければ String になる（CRuby の
  `rb_check_id`）。決められないので、尋ねたら止める
- 例外どうしの `equal?` と `==` は、同じものとわかるときだけ答える。前は、中身が同じ別の例外の `==` を、いつも true としていた（CRuby は backtrace も比べる）

## トップレベルの `include`・`private`・`public`・`define_method`

main のこれらのメソッドは、Object の同じメソッドに回す。`define_method` は、CRuby と同じに、既定の可視性によらず public にする。
Kernel の値に呼んだ `private` などは Module のメソッドとして動かす。

## Method と UnboundMethod

`bind_call`・`super_method`・`original_name` を足し、組み込みのメソッドを取り出したもの（`[].method(:push)`）の `call` と `&` を動かす。
`super_method` は、見つけたクラスの上から探す。可視性だけを変えた行とモジュールの UnboundMethod は止める。別名も止める。CRuby 4.0.4 では、
`class B < A; alias f f; end` の `B.new.method(:f).super_method` が、先に `B.new.f` を呼んでいなければ A のメソッド、呼んでいれば nil になるため。

## 前からあった違う値

検査で見つけて直したもの。どれもクラスの表の読み方だけの誤り。

- include していないオブジェクトに結びつけたモジュールのメソッドの `super` が、どこにも進まなかった
- 同じモジュールが祖先に2度あり、後のほうの可視性だけを変えると、`super` が前のほうに戻って終わらなかった
- 可視性だけを protected に変えたメソッドを、本体のあるクラスのものとして調べていた
- `K::X` が、Object に include したモジュールの定数を見つけなかった
- `super` で method_missing に Symbol でない名前を渡したときは、ArgumentError
- prepend したクラスの `remove_method` と、特異クラスを持つオブジェクトの `public_method` の失敗は、文面に番地が入るので止める

## 確かめたこと

- `harness/world_check.rb` に、トップレベルの `include` など、例外の中身、Method の値を足した。最後の版で、種を9つ変えて4,500本で違い0
- 前から一致していた Spinel のテスト1,496本の結果は変わらない
- `tests/class_world/error_parts.rb`
