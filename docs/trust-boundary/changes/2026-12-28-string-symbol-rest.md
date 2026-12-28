# String と Symbol の残りのメソッドと引数の形

docs/decisions/2026-12-28-string-symbol-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.LabelFrames.program_output` | tests/programs/label_frames.rb の全体の出力。Symbol の `clamp`・`between?`、`split(nil, n)`、ASCII-8BIT の `[]=`・`slice!`、FrozenError を使う |
| `Specs.LabelFrames.shelved_sym`・`shelf_sym` | どの Symbol を渡しても、`between?(:b, :y)` は名前の順で範囲の中にあるかを、`clamp(:b, :y)` は範囲に収めた Symbol を返す |
| `Specs.LabelFrames.shelf_shelved` | `clamp(:b, :y)` の結果に `between?(:b, :y)` を聞けば、いつも true |

## 主張の変更

弱めた主張はない。`justErr?_none`（`ljust` などの幅の例外が出ない条件。StrQueryLemmas.lean）は、どちらのモードでも成り立つ形に一般化した。

## 意味論の範囲

- `encode`・`encode!`・`force_encoding`・`scrub`・`scrub!` の引数（`Encoding` のオブジェクト、US-ASCII、知らない名前）と、変換できないときの例外
- ASCII-8BIT と壊れた UTF-8 の String の `[]=`・`insert`・`slice!`・`succ`・`ljust`・`rjust`・`center`・`upcase(:ascii)` など・`split(x, 1)`・`to_sym`
- `split`・`lines`・`each_line`・`index`・`rindex`・`byteindex`・`byterindex`・`match`・`match?`・`start_with?`・`upto`・`between?`・`clamp`・`slice!`・`[]=` の、数でない位置・
  正規表現・nil・型の違う引数
- Symbol の `between?`・`clamp`・`match?` の、Symbol でない引数
- 数の読み取り: Spinel モードの `0d` の接頭辞、`to_r` の大きい指数、`to_c`、ASCII でない文字を含む String、`to_i(base)` の RangeError
- 凍結した String を書き換えるメソッドの、FrozenError と引数の例外の順
- Spinel モードの、2^30 バイトを超える `*`（ArgumentError）と `ljust` など（NoMemoryError）
- `values_at` に渡す長い Range: Spinel モードの Struct の、終わりが 2^63 - 1 のとき（IndexError か nil の並び）。両モードの Struct と MatchData の、長さの和が
  上限を超えるときの例外。和が 2^63 以上なら対象外
- ASCII-8BIT の String の `[]`・`slice`・`slice!`・`partition`・`rpartition` で見つけた String の引数は、引数のエンコーディングで返す（前は受け手のもので、違う値だった）
- 例外クラス `NoMemoryError`・`Encoding::UndefinedConversionError`・`Encoding::InvalidByteSequenceError`・`Encoding::ConverterNotFoundError`
- 新しく対象外にした形: CRuby モードで、`slice!` が ASCII だけを残すとき。名前のない制御文字を含む String を US-ASCII にするとき。Spinel モードで、終わりが 2^63 - 1 の Range を
  `Array#values_at` に渡すとき。変換できない例外の `error_char`・`error_bytes` など（この例外だけが持つメソッド）

## 信頼する基盤

- `harness/fresh_strings.rb`・`harness/string_flow.rb`: `force_encoding` を書き換えるメソッドに数える。`[]=` の受け手は、String のリテラルが届きうるときだけ、作り方をたどる
- `harness/ast.rb` の `refuse_nil_size`: どのオブジェクトも持つ `call` を定義し、大きさの決まらない Enumerator を作りうるファイルは読まない
- `harness/ast.rb` の `EXC_CLASSES` に、上の例外クラスを足した。`harness/source_rewrite_small_calls.rb` は NoMemoryError の定義を足さなくなった
- `harness/source_rewrite_struct_bases.rb`: Struct をクラスに書き換えるとき、`s[*i]`・`s&.[](i)` のように関数に置き換えない呼び出しがあれば、
  `[]`・`[]=` をクラスに残す（前は対象外で止まっていた）
- `harness/library_sources/core_struct.rb`: `dig` に小数を渡す形を、整数に直してから範囲を調べる。int64 に収まらない番号は対象外
- `harness/source_rewrite_namespaces.rb`: 書き換えが入れたクラス（`__sr` のつく名前。元のファイルのコメントの外にこの形の名前があれば書き換えない）は、読む前に必ずあるとする。ファイルと `rescue` を一緒に使うプログラムを
  読めるように戻した（#619 から読めなくなっていた）
- 検査: `str-sym-check`（`harness/str_sym_check.rb`）。`tables-check` は、例外クラスが持つメソッドの名前が、意味論の表（`excPublicNames`）に全部あるかも調べる
