# String の split・sub・列挙の残りと、計算で作った文字列の書き換え（2026-12-25）

## 決めたこと

`Eval.lean` は変えない。同じ値を返す別の書き方がある形を読む前に書き換え、計算で作った文字列を包む場所を広げる。

### 書き換え（`harness/source_rewrite_strings.rb` の `StringFormPass`）

| 書き方 | 読み方 |
| --- | --- |
| `s.split(nil)` | `s.split(" ")` |
| `s.split(nil, n)`・`s.split(" ", n)` | 前の空白を落としてから、空白の並びで n 個までに分ける関数 |
| `s.each_byte.sum`・`s.each_codepoint.with_index.map { … }` など | `s.bytes`・`s.codepoints`・`s.grapheme_clusters` の配列 |
| `s.lines("")`・`s.each_line("") { … }` | 空の行で区切った並びを作る関数 |
| `s.gsub("a", "[\\&]")` | `s.gsub(/a/, "[\\&]")` |
| `s.gsub!("a") { … }`・`s.sub!("a") { … }` | パターンを正規表現にする |

列挙は、値が配列と同じになるメソッドを続けて呼ぶものだけを読む。`next`・`inspect` のように Enumerator を値として使う形と、
値を使う `with_index { … }`（値は受け手の String）は、これまでどおり対象外で止まる。ブロックの中で文字列を書き換えうるものも読まない。

これらの形は、書き換えなくても読めるが、意味論の対象外で止まる。`harness/ast.rb` は、この形を見つけると書き換えたものを読む。

### `$1` を読むメソッドの中（`LastMatchPass`）

- `s.split(/-/)` を、後ろにある `s.gsub(/(.)/) { $1 }` と一緒に使える。ブロックの中の `$1` は、ブロックに入るたびに決まるため
- 文字列のパターンの `s.sub("a", "b")`・`gsub`・`scan` は、残した `$~` を後で読まなければ、`$~` に触れない関数の中で呼ぶ

### 計算で作った文字列（`harness/fresh_strings.rb`）

書き換えできる String にして変数や配列にしまう式に、次を足した。どれも、呼ぶたびに新しい String を返す。

- `xs.join`・`"%d" % n`
- `map`・`collect`・`filter_map`・`Array.new(n) { … }` のブロックの値
- 後で書き換える変数に入れる `a + b` と `s[0, 2]`。文字列かどうかは実行時に見る。配列や Hash の `[]` は、しまってある
  String そのものを返すので包まない

メソッドの戻り値にした `xs.join` と `"%d" % n` は包まない。そのメソッドの仕様を、ヒープを使わずに書けるようにするため。
`map` の値は、`<<` に整数を渡すほかに書き換えるメソッドがないプログラムでは包まない。長い配列を作るプログラムが遅くなる。

## 確かめ方

- `harness/string_form_check.rb`（`make check` の `string-form-check`）: 上の形をランダムに並べ、CRuby・Spinel・意味論の出力を比べる
- `harness/source_rewrite_check.rb`: 書き換えが当てはまる Spinel のテスト 46 本の前後を CRuby で比べ、違いがない
- `tests/programs/string_forms.rb` は、CRuby・Spinel・意味論で出力が同じ

Spinel のテスト 16,992 本を、変える前（正規表現の2つの変更を重ねた版）と比べた。読んだ後の AST が変わったのは 286 本。新しく 16 本が
期待どおりの出力になり、期待どおりでなくなったものと、新しく違う出力になったものはない。

## 読まないもの

- `:ab.to_s << "c"`。CRuby の `Symbol#to_s` は新しい String を返し、固定した Spinel は凍結した String を返す
- 文字列のパターンの置き換えの、当たった所の前と後ろを指す書き方。固定した Spinel は展開しない
- `\r\n` で終わる行がある文字列の `lines("")`
- `s.each_line(nil) { |l| l << "x" }`。CRuby は s そのものを渡す

意味論を変えないと読めないもの:

- 引数の数や型が合わないときの例外（`"a".count`・`"a".delete`・`"a".strip(1)`・`"a".scan(1)`・`"a".rindex(nil)`）
- `tr` の `\\-` のような、逆斜線で始まる指定
- ブロックの中で受け手を書き換える `scan`
- バイト列の String の `split`・`sub`
- 実行時に nil になる区切りの `split(x)`
