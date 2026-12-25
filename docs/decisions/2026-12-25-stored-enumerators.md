# ブロックなしの map などが返す Enumerator を、変数に入れて使う形を読む（2026-12-25）

## 決めたこと

`e = h.map`・`e = xs.bsearch` のように、組み込みの値のブロックなしのメソッドが返す Enumerator は、意味論が読むものと、
`BlocklessPass`（`harness/source_rewrite_enum_blockless.rb`）が読むものを除くと、動かすと対象外で止まっていた。
`Eval.lean` を変えずに、読む前の書き換え `StoredEnumPass`（`harness/source_rewrite_stored_enums.rb`）で読む。

```ruby
e = h.map                   e = __sr_stored_map(h)
e.with_index(1) { … }       def __sr_stored_map(r) = r.is_a?(Hash) ? Stored__sr.new(r, 'map', nil) : r.map
```

`Stored__sr` は、受け手とメソッドの名前を覚えるふつうのクラス。ブロックを渡されたときに、元のメソッドを呼ぶ。
受け手は動かすときに分けるので、意味論がもう読む受け手（配列の `map` など）は元のまま。

- 読むメソッドは、配列・Hash・Range の、ブロックに値を渡すもののほとんどと、このファイルの Enumerable のオブジェクトの `each_slice` など
- `xs.sort_by(&b)` の b が nil になりうるときは、`b.nil?` で分ける
- `with_index`・`each_with_index` をブロックなしで重ねた形も、同じクラスのオブジェクトになる
- `next`・`peek` は、受け手を変えないメソッドのときだけ読む。CRuby は、次を聞かれたときに受け手のいまの中身を読む。配列や Hash を
  書き換えるメソッドがあるファイルでは、配列は `next` のたびに読み直し、Hash と、次の値の場所が受け手の長さで変わるもの（`reverse_each`・
  `each_slice` など）は対象外で止める。`map` などのブロックが受け手を変えたときも止める
- 変数に入れたり、メソッドに渡したりする `xs.lazy`（`LazyPass`）は、ほかの Enumerator から作ったものも読む

代わりのクラスで結果が CRuby と違いうるところは、`__sr_out_of_model` で止める（`map!` の途中の値、`find` の Enumerator の `size` など）。

自作の Enumerable の `each` は、途中で印字などをするかもしれない。値を全部集めてから回すと順が変わるので、`first`・`map`・`sum` は1つずつ回し、
ほかの集めてから回すメソッドは対象外で止める。

## 書き換える条件を絞ったこと

広く書き換えると、前は一致していた Spinel のテストが 19 本止まった。ファイルに足したクラスのせいで、関係のない行の読み方が変わるためで、
原因は次の4つ。

| 原因 | 直し方 |
| --- | --- |
| `xs.map(&b)`・`xs.map(&:to_s)` は、同じ名前のメソッドを定義したクラスがあると読めない | `&` で渡す名前は、代わりのクラスに定義しない |
| `each` が値を2つ渡すと、`&:name` を読めない | 2つ渡す形が要らないファイルでは、1つだけ渡す `each` にする |
| 名前を Symbol で持つと、その名前のメソッドを定義していると見なされる | 名前は文字列で持つ |
| ほかの書き換えが要らないファイルまで、全部の書き換えを通していた | Enumerator と lazy の書き換えだけを先に試す（`harness/ast.rb` の `handed_program`） |

受け手が配列や整数の Range に決まっているとき、`b` にいつも Proc が入るとき、同じ名前のクラスの関数があるときも書き換えない。

## 効果

Spinel のテスト（`16,992` 本）を、変更の前と後で比べた。読み方が変わったのは 189 本で、CRuby と一致するものは 64 本から 115 本に増えた。
違う結果になったものはない。前は一致していて止まるようになったものは 3 本ある。

## 読まない形

- `loop { e.next }` の値を使う形（StopIteration の `result`）
- `instance_variables`・`Marshal` など、代わりのクラスが見えてしまう書き方のあるファイル
- 代わりのクラスにないメソッドを呼ぶ形。動かすと対象外で止まる
