# ブロックなしのメソッドが返す Enumerator を、意味論で扱う（2026-12-29）

## 困りごと

Spinel のテストのうち 164 本が、オブジェクトの表示・並べ替え・Hash のキーか、Enumerator で止まっていた。Enumerator で止まるものは、原因が2つに
分かれていた。

- 意味論の Enumerator は、`each`・`map` など一部のメソッドのものだけだった。`select`・`sort_by`・`group_by`・`each_entry` などを
  ブロックなしで呼ぶと、対象外で止まる
- 読む側は、足りないメソッドを代わりのクラス（`Stored__sr`）で補っていた（docs/decisions/2026-12-25-stored-enumerators.md）。代わりのクラスは
  Enumerator ではないので、`class`・`inspect`・`is_a?`・`+`・`respond_to?` などが見えるファイルでは使えず、印を置いて止めていた

## 決めたこと

- **代わりのクラスをやめ、意味論の Enumerator に1つにまとめる**: Enumerator は、受け手・メソッドの名前・引数を覚えるヒープのオブジェクト。
  Array・Hash・Range・Set・Struct・Enumerator と、Enumerable を include したクラスの、ブロックなしの呼び出しは、どれも同じ形を作る。
  `StoredEnumPass` と `BlocklessPass` は消した
- **ブロックの値を、CRuby と同じところへ返す**: `e.with_index { … }` のブロックの値は、もとのメソッド（`select` など）が使う。`e.to_a` のように
  自分で集めるメソッドでは、もとのメソッドに nil が返る。どちらになるかは、値を回しているメソッドを外側へたどって決める（`packRetIn?`）。
  途中で変わる組（`each_slice` など）は対象外で止める
- **`next` は初めから回し直す**: CRuby は、途中で止めた Fiber の続きから回す。意味論には止めた計算を持つ場所がないので、`next` のたびに
  初めから回し、前に渡した数だけ飛ばす。これが CRuby と同じになるのは、回しても出力も状態の変更もないときだけなので、受け手から届く
  オブジェクトの写しを覚えておき、変わっていたら対象外で止める（`runBeginO`・`runEnd`）
- **`Enumerator::Chain`・`Enumerator::Product` は、つないだものの配列を持つオブジェクトにする**: メソッドは Enumerator と同じ本体から作り、
  回し方だけを分ける。`Enumerator#+` は、足す相手によって整数の足し算と区別できないので、受け手が Enumerator だと文面からわかるときだけ読む
- **`to_enum` は3つに分ける**: 組み込みのメソッドが返すもの（`size` も同じに答える）、利用者が書いた `to_enum(:m)`（`size` は nil）、
  ブロックで `size` を決めるもの（`size` を聞かれたら対象外）
- **ArithmeticSequence は、添字に使える**: `xs[(0..).step(2)]` と `xs[1.step(9, 4)]`。端が小さい整数でなければ対象外
- **オブジェクトの `hash` は、中身から作る**: Hash・Set・Struct・Data の `hash` を、CRuby と同じく要素の `hash` から決める。Hash と Set は順によらない

## 考えた別の案

- 代わりのクラスのまま、`class` や `inspect` を足していく: 見えるものを1つ足すたびに、代わりのクラスかどうかを答える書き換えが増える。
  定理の対象になるコードも、利用者が書いたものから離れる
- `next` のために、止めた計算を意味論に入れる: 評価器の形が変わり、`DenoteCorrect` をはじめほとんどの証明を書き直すことになる

## 見つけて直した違う値

どれも、この変更を作る途中で、新しい `enum-maker-check` が見つけた。

- Product の `each { … }` は、受け手でなく nil を返す
- `respond_to?(:next)` は、Chain と Product では false
- Chain のブロックの値は、つないだものの `each` にそのまま返る
- Lazy の段は、ブロックの値を写していない。ブロックの値を使う Enumerator から `lazy` を作る形は、対象外で止める

RESULTS

## 残り

- 受け手のない `to_enum` で、`each` が引数を取るクラスのあるファイル
- Lazy を最後まで使わない形（7本）、`self.inspect` を定義したファイルのクラスの値（5本）
- `Array#join` に渡したオブジェクトの要素、自作の `hash`・`eql?` が状態を変える形
- `y` を `<<` と `yield` のほかに使う `Enumerator.new`（`&y`、`y.to_proc` など）
- ArithmeticSequence をキーにした Hash を、別に作った同じ列で引く形
