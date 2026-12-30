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
  オブジェクトと、前に渡したものの写しを覚えておき、変わっていたら対象外で止める（`runBeginO`・`runEnd`）
- **`Enumerator::Chain`・`Enumerator::Product` は、つないだものの配列を持つオブジェクトにする**: メソッドは Enumerator と同じ本体から作り、
  回し方だけを分ける。`Enumerator#+` は、足す相手によって整数の足し算と区別できないので、受け手が Enumerator だと文面からわかるときだけ読む
- **`to_enum` は3つに分ける**: 組み込みのメソッドが返すもの（`size` も同じに答える）、利用者が書いた `to_enum(:m)`（`size` は nil）、
  ブロックで `size` を決めるもの（`size` を聞かれたら対象外）
- **ArithmeticSequence は、添字に使える**: `xs[(0..).step(2)]` と `xs[1.step(9, 4)]`。端が小さい整数でなければ対象外
- **オブジェクトの `hash` は、中身から作る**: Hash・Set・Struct・Data の `hash` を、CRuby と同じく要素の `hash` から決める。Hash と Set は順によらない

- **`to_enum` で作った印は、Enumerator の中に1つ置く**: `[1, 2].each` と `[1, 2].to_enum(:each)` は、受け手もメソッドの名前も同じで、`size` だけが違う

## 考えた別の案

- 代わりのクラスのまま、`class` や `inspect` を足していく: 見えるものを1つ足すたびに、代わりのクラスかどうかを答える書き換えが増える。
  定理の対象になるコードも、利用者が書いたものから離れる
- `next` のために、止めた計算を意味論に入れる: 評価器の形が変わり、`DenoteCorrect` をはじめほとんどの証明を書き直すことになる

## 見つけて直した違う値

新しい `enum-maker-check` と、既存の検査が見つけた。

- Product の `each { … }` は、受け手でなく nil を返す
- `respond_to?(:next)` は、Chain と Product では false
- Chain のブロックの値は、つないだものの `each` にそのまま返る
- Lazy の段は、ブロックの値を写していない。ブロックの値を使う Enumerator から `lazy` を作る形は、対象外で止める
- 凍結した配列への `a[-9] = 5`（添字1つ、先頭より前）は、CRuby では FrozenError でなく IndexError。CRuby は、小さい整数の添字の代入を
  近道（`vm_opt_aset`）で処理し、そこでは凍結より先に添字を調べる。`a[-9, 1] = 5`・`a[2**70] = 5` と、`send`・`a.[]=(*[-9, 5])`・
  Method の値・Array を継承したクラスの値では、凍結が先。Spinel はいつも凍結が先。意味論は、この違いを `frozenStoreName` で写す。
  読む側は `send` などを `a[i] = v` に直して読むので、`freeze` のあるファイルで負の添字になったら、対象外で止める（`sent_index`）
- トップレベルに `def sum` のあるファイルで、`e.respond_to?(:sum)` が false になっていた（途中の版の誤り）。Enumerator には、読む側の表でなく
  意味論が答える
- 同じファイルで、名前が動かすまで決まらない `[3].respond_to?(n)` も、配列・Hash・String などで false になっていた（前からの誤り）
- 終わりのない文字列の範囲の代わりのクラス（`Range::v`）は、ブロックが値を書き換えると次の値がずれていた（前からの誤り）。CRuby と同じに、
  次の文字列を先に作る
- String の `sum` に、`to_int` を持つオブジェクトを渡すと、TypeError になっていた。対象外で止める
- `"ab c".split(/ /x)` は、CRuby では `["ab", "c"]` なのに、1文字ずつ分けていた（前からの誤り。全体チェックが見つけた）。CRuby の `split` は、
  文面が空白1つの正規表現を、`x` の印があっても空白1文字で分ける。`sub`・`scan`・`partition` などでは、`x` の印の空白は空の正規表現のまま。
  意味論は `reSplitProgOf?` で区別する。Spinel はどれも空の正規表現として扱う
- `"a\nb".to_enum(:each_line)` が、1行ずつでなく全体を1つ渡していた（途中の版の誤り）。引数のない `each_line` の区切り `"\n"` を覚えていなかった
- `each` に `ensure` のあるクラスで、`next` が値を渡した後の `ensure` まで動かしていた（途中の版の誤り。rewrite-mix-check が見つけた）。CRuby の
  止まった Fiber は、まだそこへ進んでいない。値を渡した所と、抜けた後とで、出力の数と受け手や渡した値から届くものを比べ、違えば対象外で止める。
  `ensure` が例外を起こすか、また値を渡すときも止める
- `each` が作った配列などを `next` が渡すと、続きの値がずれていた（途中の版の誤り。レビューが見つけた）。初めから回し直すと、`each` の中の配列は
  前に渡したものと別になる。受け取った側がそれを変えたら（`%run_begin`）、`each` がその後にそれを変えるか、別の値や受け手の中で渡すか
  結果に入れたら（`runStray`）、対象外で止める。同じ値をもう一度渡すだけなら、前に渡したものを返す（`runSame?`。`cycle` など）
- 配列の `group_by`・`partition`・`sort_by`・`minmax_by`・`collect_concat` の Enumerator は、`next` の途中で配列を変えると
  `StopIteration#result` が違っていた（途中の版の誤り）。`each_slice(2).group_by` のように重ねたものも、上と同じ調べ方にした
- Struct の `each`・`each_pair`・`select`・`filter` の Enumerator の `size` が、メンバーの数でなく `size` メソッドを読んでいた（途中の版の誤り）
- `Enumerator::Product#rewind` が、つないだものを巻き戻していなかった。`to_enum(:with_index, 0)` の表示から `(0)` が落ちていた（途中の版の誤り）
- `e.to_enum(:each)` を `to_a` などで回すと、もとのメソッドに nil でないブロックの値を返していた。`[1, 2].find.to_enum(:each).to_a` が
  `[1]` になっていた（途中の版の誤り）
- `Enumerator.new` の値の `each_slice(n)` から `next` で受け取った配列を変えると、次の塊に混ざっていた（前からの誤り）
- `size` を定義していて nil を返すクラスの `each_slice(2**60)`・`each_cons(2**60)` は、CRuby では ArgumentError なのに、ふつうに回していた
  （前からの誤り。同じ検査が見つけた）
- `stringio` を使うファイルで、`(-"a").equal?(-"a")` が false になっていた（前からの誤り）。`"a".freeze` と同じに、読まない
- Struct をクラスに書き換えた後のファイルで、`instance_variable_get` を組み込みの値に使うと、書き換えが置く `__sr_slot` の名前が
  Struct の中のものと重なり、定義が抜けて NoMethodError になっていた（前からの誤り）。組み込みの値の表の側を `__sr_value_slot` に変えた
- 条件の中で `class String` を開いて `partition` などを定義したファイルで、もとの `partition` が書いた `$1` が nil になっていた
  （前からの誤り。組み合わせのランダムな差分テストが見つけた）。もとのメソッドを、足した def の中から呼んでいたため。読まない形にした

## 結果

- Spinel のテストの一致は 10,695 本から約 10,765 本（約 70 本の増）。10,695 は、数え直しの 10,562 に、その後の2つの変更の 71 本と 62 本を足した数で、同じ時期の
  PR #633・#635 の分は含まない。違う値はない
- 対象にした 164 本のうち、残りの多くは、別の理由でも止まる（下の「残り」）
- 仕様の例: `Specs/SealedSlots`（凍結した配列への代入が、添字によって IndexError か FrozenError になる）、`Specs/RelayOrder`（`chain` でつないだ順）、
  `Specs/NumberLines`（代わりのクラスがなくなり、意味論の Enumerator についての証明になった）

## 残り

- 受け手のない `to_enum` で、`each` が引数を取るクラスのあるファイル
- 要素が3つ以上の `xs.sort_by.to_a`（2本。前は代わりのクラスで一致していた）。キーが全部 nil になり、同じキーどうしの並びは CRuby が
  定めないので、意味論が対象外で止める。`to_a` は並べた結果を使わないので、そこだけ読めるようにできる
- Lazy を最後まで使わない形（7本）、`self.inspect` を定義したファイルのクラスの値（5本）
- `Array#join` に渡したオブジェクトの要素、自作の `hash`・`eql?` が状態を変える形
- `y` を `<<` と `yield` のほかに使う `Enumerator.new`（`&y`、`y.to_proc` など）
- ArithmeticSequence をキーにした Hash を、別に作った同じ列で引く形
