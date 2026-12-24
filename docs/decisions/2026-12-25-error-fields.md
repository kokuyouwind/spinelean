# 例外の receiver・args・key と、受け手が持たないメソッドの呼び出しを読む（2026-12-25）

## 決めたこと

意味論の例外は、クラスと message だけを持つ。`e.receiver`・`e.args`・`e.key` は値を持たないので対象外で止まり、ふつうのクラスのオブジェクトに
ないメソッドを呼ぶと、NoMethodError ではなく対象外で止まっていた。`Eval.lean` を変えずに、読む前の2つの書き換えで読めるようにする。

### 受け手と引数を控える（`ErrorFieldsPass`）

例外を起こしうる呼び出しの直前に、受け手・名前・引数を1つの変数に控え、rescue の先頭で取り出す。

```ruby
begin                                    begin
  x.foo(1)                                 ($__sr_call = [x, "oof", [1]]; x.foo(1))
rescue NoMethodError => e                rescue NoMethodError => e
  p e.args                                 __sr_1 = __sr_error_note(e); p __sr_error_args(e, __sr_1)
end                                      end
```

控えたものが、その例外を起こした呼び出しのものとは限らない。間に、例外を起こさずに終わった呼び出しが挟まることも、控えない呼び出しが
例外を起こすこともある。そこで、控えた受け手と名前から例外の message を作り直し、`e.message` と同じときだけ使う。違えば対象外で止める。
そのため、控える場所に漏れがあっても、違う値は出ず、止まるだけになる。

- `raise KeyError, "…"` のように自分で起こした例外は、CRuby と同じに ArgumentError（`no receiver is available`）にする
- `raise`・`raise e` で起こし直した例外は、受け取ったときに控えたものを引き継ぐ
- rescue の外で読む `e.receiver` は、覚えておいた例外のうちクラスと message が同じものが1つだけのときに答える。2つ以上あれば対象外で止める
- `NameError.new(msg, name, receiver: r)` のように、受け手を渡して例外を作るファイルは書き換えない

### ないメソッドの呼び出し（`LacksPass`）

`respond_to?` のためのクラスごとのメソッドの一覧（docs/decisions/2026-12-24-respond-to.md）で、呼ぶ前に受け手のクラスを調べ、
一覧になければ NoMethodError を起こす。どのクラスにもない名前の呼び出しは、いつも例外にする。

```ruby
o.push(1)     (__sr_lacks_1(o, "hsup"); o.push(1))
o.zork        __sr_lacks(o, "kroz")
```

調べる文を足すと、読み方が変わり、証明の対象も変わる。そこで、このファイルの rescue が受け取りうる呼び出しだけに足す。
この段は、そのままで読めるファイルのうち `rescue` のあるものにも使う（意味論は、呼び出しを読んでから対象外で止まるため）。
足したために後の段が読める形にできなくなるファイルがあるので、読めなければ、この段だけを外してもう一度読む。

## 書き換えないもの

`source_rewrite_check.rb` を Spinel のテスト全部に流すと、はじめは 74 本で前後が違った。次のものを書き換えないようにして、全部同じになった。

- 足した NoMethodError は、名前・受け手・引数を持たない。例外から `name` などを読みうるファイルには `LacksPass` を使わない
- 例外のクラスを開き直すもの、例外のクラスが自分で `receiver` などを定義するもの、`method_missing` から引数を変えて `super` を呼ぶもの
- クラスの `name`・`to_s`・`inspect` を定義し直すもの（message の中の書き方が変わる）と、`inspect` が変数を書き換えるもの
- 組み込みのクラスにメソッドを足すライブラリを `require` するもの、`BasicObject` のあるもの

「どのクラスにもない名前」には、`Process::Status` のようにクラスの中のクラスが持つ名前も入れない。この名前は `respond_names.rb` の `INNER` にあり、
`tables-check` が固定した CRuby と比べる。

## 効果

`rescue` か例外のクラスの名前などがある Spinel のテストと `tests/programs/` の 7,154 本のうち、読む文面が変わったのは 746 本。
CRuby と一致するものが 122 本から 191 本に増えた。一致しなくなったものはなく、違う出力も増えていない。
読めなくなったものが1本ある（`issue_3027.rb`。前は途中で対象外になっていた）。

## 確かめ方

- `harness/error_fields_check.rb`（`make check` の `error-fields-check`、150 本）: 例外を起こす呼び出し・起こさない呼び出し・起こし直し・
  入れ子の rescue・ないメソッドを混ぜたプログラムを作り、CRuby と意味論の出力を比べる。種を変えて 2,000 本ほどを流した。
  見つかった違いは1件で、前からある意味論の誤りだった（下の「残り」）
- `harness/source_rewrite_check.rb` で、読む文面が変わった 746 本の書き換えの前後を CRuby で比べ、全部同じだった（145 本は、
  対象外の印を通るなどで比べられない）
- `tests/programs/` の `error_fields.rb`・`ring_bell.rb` で、CRuby・Spinel・意味論の一致を確かめた。仕様は `Specs/RingBell`

## 残り

- 凍結したオブジェクトの変数への代入の FrozenError は、`inspect` を定義していても意味論が対象外で止まる（`Eval.lean`）
- クラスの値・`Rational`・`Time` など、組み込みの値にないメソッドの呼び出し
- 受け手を渡して作る例外、`e.receiver` が `BasicObject.new` の値になるもの
- 凍結した配列に、Hash だけが持つ `update` をブロックつきで呼ぶと、意味論は NoMethodError でなく FrozenError にする（前からある誤り。
  `harness/ast.rb` が名前だけを見て凍結を調べる）。`error_fields_check.rb` はこの形を作らない
