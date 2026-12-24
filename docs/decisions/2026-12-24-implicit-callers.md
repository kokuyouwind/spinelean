# 組み込みのメソッドが中で呼ぶ名前（`to_s`・`each` など）の定義し直しを読む（2026-12-24）

## 決めたこと

`class Integer; def to_s = "I"` のように、組み込みのメソッドや構文が中で呼ぶ名前を組み込みのクラスで定義し直すファイルを、書き換えで読む。
意味論（`Eval.lean`）は変えない。前は、名前だけを見て断っていた（[2026-12-23-core-class-rewrite.md](2026-12-23-core-class-rewrite.md)）。

中で呼ぶかどうかは、名前でなく、そのファイルが使う操作で決まる。`Array#size` を定義し直しても、`[1, 2].map { … }` は `size` を呼ばない。
そこで次の2つに分ける。

1. **そのファイルの操作が中で呼ばないなら、そのまま関数にする。** 新しい定義を呼ぶのは、文面に書いた呼び出しだけになる
2. **`to_s` と `to_proc` は、中で呼ぶところを文面に書き出す。** 式展開・`puts`・`print`・`join`・`String(x)` と、`&x`

```ruby
class NilClass
  def to_s = "-"
end

puts "[#{x}]"
```

書き換えた後は次のようになる（見やすく並べ直した）。

```ruby
def __sr_NilClass_to_s(__sr_self) = "-"
def __sr_on_to_s(r) = r.is_a?(NilClass) ? __sr_NilClass_to_s(r) : r.to_s
def __sr_core_text(r) = r.is_a?(String) ? r : __sr_core_str(__sr_on_to_s(r))

puts "[#{__sr_core_text(x)}]"
```

### 何が何を呼ぶかは CRuby で測る

`harness/implicit_callers_probe.rb` が、名前を1つずつ組み込みのクラスで定義し直し、51 個の値と引数の組み合わせで組み込みのメソッドと構文を総当たりして、
中で呼ばれたものを `harness/implicit_callers.rb` に書き出す（約 500 個の名前、4コアで10分）。CRuby は、組み込みの演算子が
定義し直されていないときだけ呼び出しを省くので、定義し直した状態で測る。

- CRuby のソースを読んで表を手で作る案は採らなかった。C の関数と Ruby で書かれた組み込みが混ざっていて、漏れを見つける方法がない
- `Rational`・`Complex`・`Time`・`Set`・`Enumerator` の値が関わるときだけの呼び出しは、`op@Time` のように分けて書く。その値を作りうる語がファイルに
  なければ数えない

実測なので、試していない組み合わせの呼び出しは表に入らない。抜けがあると、元と違うプログラムを読むことになる。次のランダム差分テストで確かめる。

### 確かめ方と、見つけて直した誤り

`harness/core_class_check.rb --kind implicit`（`harness/implicit_call_program.rb`）は、定義し直したメソッドが呼ばれるたびに番号を記録するプログラムを作り、
書き換えの前後で記録と出力を比べる。値に出ない呼び出しの抜けも見つかる。これで次の4つを見つけて直した。

- `1.step(5, 2).to_a` が `Integer#<` を呼ぶことが、表になかった（測る値に `ArithmeticSequence` を足した）
- Range の `to_s` は、両端の `to_s` を呼ぶ
- `&:sym` は、`Symbol#to_proc` を定義し直すとその定義を呼ぶ（読まない）
- `&true` は、`TrueClass#to_proc` があればそれを呼び、なければ TypeError になる

直した後は、4つのシードで作った 16,000 本のうち、書き換わって動いた 9,994 本が全部同じだった。

### ふつうのクラスの `to_s`

`class Tag; def to_s = "tag"` だけのファイルを読めていなかった。`harness/ast.rb` は書き換えなしで読めたファイルを書き換えないが、意味論は `to_s` を持つ
クラスを断る。`to_s` のあるクラスが残ったときは、書き換え（`OperatorPass`）で読めるならそちらを使うように直した。

### 演算子

置き換えてよい演算子に `/`・`%`・`**`・`&`・`|`・`^`・`>>`・`<`・`>`・`<=`・`>=` を足した。上の表で、中で呼ぶ操作があるファイルは断る。

## 書き換えないとき

- `inspect`・`initialize`・`respond_to?`・`to_str`・`==`・`<=>` など。`inspect` は `p` と例外の文面、`==` は `case` や `include?` など、呼ぶところが広い
- `Range#each` を置き換えて `map`・`to_a` などを使う形（前の決定どおり対応しない）
- `Numeric` などを継承したクラスの値。測っていない
- `to_s` を定義し直し、ヒアドキュメントの中で式展開するか、`format`・`message`・`inspect` を使う形

## 結果

`harness/coverage.rb spinel`、16,921 本。前後とも、#520 までを含む main の意味論で数えた。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4552 | 4600 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 43 | 45 |
| 意味論の対象外 | 2415 | 2438 |
| 読めない | 9903 | 9830 |

新しく読めるのは 73 本で、不一致はない。`harness/source_rewrite_check.rb` を `test/reject/` も含む 18,755 本に流すと、書き換わる 6,324 本のうち
比べられない 230 本と、`harness/ast.rb` が断る2本（main でも同じに違う）を除いて、全部同じに動いた。

## 残したもの

`Range#each` の置き換え（約 30 本）、例外の `initialize`・`message`・`to_s`（約 35 本）、`==`（約 18 本）、`Array`・`Hash`・`String` などの継承と
`prepend`。ほかは1〜2本ずつの理由になる。
