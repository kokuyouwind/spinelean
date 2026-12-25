# 定数に渡すブロックと、値にしたクラスの new を読む（2026-12-25）

## 決めたこと

Spinel のテストのうち読めないものを理由で分けると、「キーワードを Hash として渡す引数」「`class Object` の開き直し」
「定数へのブロックつきの呼び出し」「可変長引数の受け取り」が多く残っていた。1つの直しで増える本数の多い形から、`Eval.lean` を変えずに書き換えで読む。

| 書き方 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `Kernel.proc { … }`・`Kernel.lambda { … }` | `proc { … }`・`lambda { … }` | `source_rewrite_constant_blocks.rb` |
| `base = Base; Class.new(base) { … }` | `Class.new(Base) { … }`。変数に定数を1度だけ入れたときと、どの呼び出しも同じ定数を渡す引数だけ | 同じ |
| できたクラスを使わない `Class.new(a.first) { def … }` | `nil`。親がクラスだと決まり、作ったときに動くコードがないときだけ | 同じ |
| `initialize` がブロックを受け取るクラスを値にした `k.new(…)` | `k` がそのクラスかを `==` で見て、呼び分ける | `source_rewrite_forms.rb` |
| 既定値のブロックを持つ Hash の `h.to_proc` と `&h` | 1つの引数を取り、`h[k]` と同じに値を返す lambda | `source_rewrite_dispatch.rb` |
| 組み込みのクラスか Object にメソッドを足したプログラムの `x.public_send(m)` | そのまま。`m` が足した名前だったら、意味論の対象外で止まる | `source_rewrite_core.rb` |
| ファイルを使うプログラムの `String.new(capacity: 16)`・`unpack1("C", offset: 1)` など | ファイルを使わないプログラムと同じ | `source_rewrite_builtin_keywords.rb` |

最後の行は、書き換えが File と IO の代わりに置いたクラスを、プログラムが組み込みのクラスを開き直したものと取り違えていた。

## 6番目のまとめの見直しで直した誤り

6番目のまとめで人の目を通していなかったファイルを、書き方を総当たりした小さなプログラムで調べ、CRuby と違う値を出す形を見つけて直した。

| 書き方 | 違い | 直し方 |
| --- | --- | --- |
| `puts t, t.gmtime` のように、後の引数が前の引数の値を変える表示 | 変える前の値を出していた | 引数を全部計算してから出す（`source_rewrite_shown_forms.rb`） |
| `s[*i] = v` の引数の数が合わないとき | 例外の文が違った | Struct は CRuby と同じ文にし、わからない受け手は対象外で止まる（`source_rewrite_plain_forms.rb`） |
| `xs.map(&:class)`・`&:inspect`・`&:to_s` | 書き換えが足したクラスの名前が出た | `x.class` と同じに読む（`source_rewrite_hidden_class.rb`） |
| ENV・Method・OpenStruct を `"a" + x` や `Float(x)` に渡したとき | 例外の文に、足したクラスの名前や違う説明が出た | その文を表示するところで、対象外で止まる（`guard_messages`） |
| Array・Hash・String を継承したクラスの値を `when o.class` や `o.class === o` で調べる形 | 一致しないことになっていた | 読まない（`source_rewrite_core_subclass.rb`） |

`Integer($stdout)` は、CRuby では IO の `to_i` を使って番号になるが、意味論では TypeError になる。標準入出力を整数に変えるプログラムは
テストになく、書き換えでは直していない（`Eval.lean` を変えるときに直す）。

## 確かめ方

`harness/constant_block_check.rb`（`make constant-block-check`）が、上の形のランダムなプログラムを、書き換える前の CRuby・書き換えた後の
CRuby・意味論で動かして比べる。

## 結果

Spinel のテストで、新しく 40 本が読めた。CRuby と最後まで一致したのは 22 本。18 本は途中で意味論の対象外になり、そこまでの出力は一致した。
違う出力はない。

## 残り

次の形は、1つの直しで読めるテストが1〜2本ずつなので、見送った。

- `raise(**h)` のように、キーワードだけを渡す `raise`
- `any?`・`count`・`sum` などに渡す `{ |*a| … }` と、`lazy` や中身のわからない Enumerator に渡す `{ |*a| … }`。渡る値の数が、メソッドと受け手の
  組み合わせで変わる
- `respond_to?`・`dup`・`is_a?` など、組み込みが中で呼ぶ名前を `class Object` で置き換えるもの
