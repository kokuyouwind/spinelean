# 組み込みのメソッドが受け取らない呼び出しと、キーワード引数の名前の重なりを読む（2026-12-25）

## 決めたこと

Spinel のテストには、書き換えが置いた「対象外の印」（`__sr_out_of_model`）で止まるものが 107 本あった。形は1本ずつ違うものが多い。
`Eval.lean` は変えずに、書き換えと読み方（`harness/ast_block_pass.rb`）で、27 本を CRuby と一致させる。

| 元の形 | 扱い | ファイル |
| --- | --- | --- |
| 開き直した `Integer` などにだけあるメソッドを、ほかの値に呼ぶ | 受け手に合わせた文の NoMethodError | `source_rewrite_core.rb` |
| `o.set(*xs)`・`Hash.new(*xs)` の個数が合わない | 受け手のクラスの `def` か、組み込みの `new` の数え方で ArgumentError | `source_rewrite_splat.rb` |
| `S.run(x, &b)`（クラスの関数）、`Enumerable` を include したクラスの値に渡す `&b` | 呼び先が `yield` に渡す値の数に合わせたブロックにする | `ast_block_pass.rb` |
| `x.round(half: :even)`・`x.step(by: 2)`・`x.lines(chomp: true)`（同じ名前の自作のメソッドがある） | 受け手のクラスで、自作のメソッドと組み込みのメソッドを呼び分ける | `source_rewrite_builtin_keywords.rb` |
| `v.resume(a: 1)` を、そのメソッドのない組み込みの値に呼ぶ | NoMethodError | `source_rewrite_keyword_box.rb` |
| `x.round(d, half: h)` の `d` が整数でない | 切り捨てて使うか、CRuby と同じ TypeError・RangeError | `source_rewrite_builtin_keywords.rb` |
| `s.lines("")` の `"\r"` を含む文字列と、実行時に決まる `""` の区切り | 段落に分ける関数 | `source_rewrite_strings.rb` |
| `h.fetch_values(…)`・`ENV.fetch(…)` の KeyError の `key` | 控えた引数のうち、ないキーを探す | `source_rewrite_error_fields.rb` |
| `nil.reduce(op)` | NoMethodError | `source_rewrite_reflection.rb` |

## 受け手ごとの例外

「対象外の印」の多くは、呼び先が決まらないので例外の文が書けない場所だった。CRuby の例外の文は、メソッドの名前と受け手のクラスだけで決まる。
次のことが文面から言えるときだけ、例外を書く。

- 例外の見え方（`message`・`class` など）を、このファイルが定義し直していない（`LacksPass.tells?`）
- 同じ名前のメソッドを、ほかのところ（`attr_reader`・`Struct.new`・`define_method`・トップレベルの `def`）で作っていない

トップレベルの `def` があると、CRuby の文は「private method」になる。意味論は「undefined method」と答えるので、`rescue` のあるファイルでは
読まない。これまでは違う文を答えていた。

## 段落の分け方

`s.lines("")` は `"\n\n"` か `"\n\r\n"` で終わる段落に分け、続く `"\n"` と `"\r\n"` を捨てる。`chomp: true` は終わりの2つの改行を落とし、その前に `"\r"` が
奇数個あれば1つだけ落とす（CRuby の動き）。`"a"`・`"\n"`・`"\r"` でできる長さ9までの文字列、約3万個の全部で、CRuby と同じに分かれることを
確かめてから書いた。

## 読まないとき

- `private`・`define_method`・`method_missing` のあるファイルの、個数の合わない `*xs`
- 24 個を超える要素の `*xs` を、いくつでも受け取るメソッドに渡す形
- `ENV.fetch` の KeyError の `receiver`
- 切り捨てる桁が、数でも変換のメソッドでもない `round(half:)`

## 残り

- 変換のメソッド（`to_int`・`to_str`）を持つ値を `Hash.new(capacity:)`・`String.new(encoding:)`・`bytesplice` などに渡す形（12本、どれも別の形）
- 組み込みのクラスを継承したクラスの `each`・`to_a`・`eql?` を、組み込みのメソッドが中で呼ぶ形（7本）。`Eval.lean` を変えるほうが素直
- `2.step(foo: 1)` など、組み込みのメソッドが知らないキーワード（2本）
- `Rational(7, 3).round(nil)` は、意味論では桁を省いたのと同じ 2 になる。CRuby と Spinel は TypeError。`Eval.lean` の `ratRoundNE` の誤りで、
  書き換えでは、変換のメソッドを持つクラスがあるファイルだけ直した
- `Method#dup`・メソッドの中の `define_method`・`Hash#merge(&b)` は手をつけていない

## 確かめ方

- `harness/misfit_call_check.rb`（`make check` の `misfit-call-check`）: ないメソッド、個数の違う `*x`、桁、段落、名前の重なるキーワード引数、KeyError を
  CRuby と意味論で比べる
- `tests/programs/misfit_calls.rb`・`missing_keys.rb`・`paragraph_lines.rb`・`pass_block_on.rb`・`shared_keyword_names.rb`: CRuby・Spinel・意味論で比べる
- `lean/SpinelSem/Specs/RegisterBill.lean`: 受け取ったブロックをクラスの関数に渡すメソッドの仕様
