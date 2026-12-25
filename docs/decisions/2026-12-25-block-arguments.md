# `&` で渡す値を読む（2026-12-25）

## 背景

意味論で `&` に渡せるのは Proc と nil だけで、受け取れるのは `&blk` を書いたメソッドだけ。`&k` の `k` が Symbol・Method・Hash か、
どのメソッドに届くかが実行時に決まる呼び出しは、読めるのに、動いてから意味論の対象外で止まっていた。`def pick(xs, &f) = xs.select(&f)` に
`&:odd?` を渡すだけでも止まる。4番目のまとめの木で数えると、`&` の値と `Symbol#to_proc` で止まる Spinel のテストは 95 本あった。

## 決めたこと

`Eval.lean` は変えず、読む前の書き換えと、`harness/ast_block_pass.rb` の読み方を広げる。

| 書き方 | 読み方 |
| --- | --- |
| `f(&x)`（`f` はこのファイルのメソッドだけ。x は Symbol かもしれない） | `f(&__sr_block_of(x))`。Symbol・Hash・Method は `to_proc` し、Proc にできない値は TypeError |
| `f(&:sym)` で、`f` がブロックに値を2つ以上渡しうる | 同じ。`:sym.to_proc` は、値の数で分けて `x.sym`・`x.sym(y)` を呼ぶ lambda |
| `f(&x)` の呼び先に `&blk` のない def があるとき | その def に引数 `&__sr_blk` を足す |
| `...` と `*xs` の書き換えが作る `f(…, &b)` で、`f` がブロックを使わない | `f(…)` |
| `xs.each(5, &x)` のように、組み込みのメソッドに Proc にできない値を渡しうる（TypeError を受け取るファイルだけ） | `&__sr_block_check(x)` |
| `x.send(m, &b)` の候補の名前 `select` | 受け手が Array・Hash・Range のときの `x.select(&b)` |
| `x.then(&b)`・`x.tap(&b)` で、同じ名前の自作のメソッドがある | 受け手がそのクラスなら自作のメソッド、ほかは組み込みのメソッド |

- 元の文面のまま読めるファイルは、書き換えたものが読めるときだけ、書き換えたほうを使う（Time や Range と同じ `better?`）。
- PackedProcPass（呼び出し元がわからない proc を、配列1つを受け取る形にそろえる段）は、組み込みのメソッドにも自作のメソッドにもなりうる
  `x.map(&b)` を、受け手のクラスで分ける。前はファイル全体を諦めていた。
- Symbol の名前の候補は、ファイルに書いてある Symbol と文字列。候補にない名前（`("si" + "ze").to_sym` など）は、意味論の対象外で止める。

## 見つけた誤り: `super` に書いたブロックがとらえる変数

`harness/ast.rb` は、ブロックを Proc にするとき、とらえる変数を先に調べる。`super(…) { |x| blk.call(x) }` のブロックは、上のメソッドが
`&blk` を受け取るなら Proc になるのに、調べるほうは Proc にならないものとして扱い、`blk` をとらえていなかった。そのため意味論では `blk` が
nil になり、CRuby と Spinel では値が返るプログラムが NoMethodError になった。とらえる変数を調べるところを `super` の読み方と合わせた。
Proc を引数で受け取ってから `super` のブロックで使う形が、これまでの検査になかったのが原因なので、`tests/programs/shipping_quote.rb` とその仕様、
ランダムな差分テストに入れた。

## 読まないもの

- `define_method(name, &x)`、`refine`・`prepend`・`method_missing` があるファイル、`def to_proc` を持つオブジェクト（ToProcPass が受け持つ）
- 値を3つ以上渡される `:sym.to_proc`、`arity`・`parameters`・`equal?` で中身を調べる Proc
- キーワードだけの def に値を渡すファイル。CRuby 4.0.4 は、同じ def を先に正しく呼んであると、引数の数を調べ忘れることがあり、引数 `&` を
  足すと答えが変わる
- ブロックつきで呼ぶ `m.to_proc`（m は変数に入れた Method。代わりの lambda はブロックを受け取れない）
- ブロックなしの `then`・`tap` になる `x.then(&nil)`

## 効果

4番目のまとめの木（071cfa24）と比べた。この理由で止まっていた 95 本のうち 41 本が、最後まで動いて期待どおりの出力になった。
新しい書き換えを合わせた数は [2026-12-25-range-values.md](2026-12-25-range-values.md) の「効果」にある。
