# 段階118: String の Range と `String#succ`・`String#upto`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階117 の次の候補の1つ目「String の Range の
`reverse_each`」を選んだ。String の Range はそれまで作る時点で意味論の対象外（`evalRange`）だったので、`reverse_each` だけでなく、
String の Range そのものを入れた。Spinel のテストに String の Range を使うものが約40本あり（`make coverage`）、`"a".."z"` は
ふつうの Ruby でもよく書く。凍結した主張は変えていない。端を変数にした既存の補題6つに「端が String でない」前提を足した（`docs/trust-boundary/changes/2026-12-06-string-range.md` の「主張の変更」）。

## 表し方

`RangeEnd`（段階97 の Float の Range の端）に `str : String → RangeEnd` を足し、`Value.frange` で表す。`Value` に構成子を足すより
波及が小さい（`Value` の比較・表示・`SpinelRun` の符号化などは `frange` のものがそのまま使える）。String の Range は、両端が String か、
一方が String で他方が nil のものだけ（`evalRange`）。String と数の組は、CRuby の `range_init` で `"a" <=> 1` が nil なので
ArgumentError「bad value for range」（それまでは意味論の対象外）。

## 意味論（`Eval.lean`）

CRuby 4.0.4 の string.c・range.c を ASCII の文字列（意味論の文字列）に写した。

- **`String#succ`・`next`**（`strSucc`、`str_succ` の写し）: 右端の英数字を進め、桁あふれ（`9`→`0`、`z`→`a`、`Z`→`A`）を左の英数字に
  運ぶ。英数字でない文字をはさんで、最後に桁あふれした英数字と種類（英字か数字か）が違う英数字に出会ったら止まり、その位置に
  文字を足す（`"a-9".succ` は `"a-10"`、`"1.9".succ` は `"2.0"`）。英数字がなければ一番右の文字を1つ進める。英数字がなく
  一番右が DEL（0x7f）の文字列は、CRuby が UTF-8 の次の文字を作るので意味論の対象外
- **要素を順に作る `StrWalk`**（`rb_str_upto_each`・`rb_str_upto_endless_each` の写し）: 両端が1文字なら文字の番号で、両端が数字だけ
  なら数で（始まりの桁数に 0 で埋める。`("08".."11")` は `"08"`・`"09"`・`"10"`・`"11"`）、ほかは `succ` で進み、終わりを越えたか
  終わりより長くなったら止まる。終わりのない Range は、始まりが数字だけなら数で、ほかは `succ` で進み続ける
- **`each`**（`strUptoO`・`walkLoop`）: `StrWalk` を進めて文字列をブロックに渡し、受け手を返す。`blockLoop` と同じ形で、添字の代わりに
  状態を持つ（`succ` の列は添字から直接は求まらず、毎回最初から数え直すと長い Range で遅い）。`blockSendO` には場合を足さず、
  `stepMoreO` に足した（段階84 の注意）
- **`String#upto`**（ブロックつき）: `each` と同じ `strUptoO`。2つ目の引数が truthy なら端を含まない。ブロックなしの `s.upto(e)` は
  Enumerator を返す（`strUptoEnumrM`）。ブロックなしで2つ目の引数を渡す形は意味論の対象外
- **Enumerable の本体**: `map`・`select`・`to_a`・`first(n)`・`last(n)`・`reverse_each`・`each_slice`・`inject` などは、Integer の Range と
  同じく Enumerable の本体が `each` で回す（`frangeBlockFallback` の始まりが Integer の場合に String を足した）。`reverse_each` は
  CRuby でも Enumerable のもの（`range_reverse_each` は終わりが Integer でなければ本体に任せる）
- **ブロックなしのメソッド**（`srangeSend`。`frangeSend` が最初に分ける）:
  - `begin`・`end`・`exclude_end?`・`to_s`・`inspect`（端を `"a"` と書く。`("a"..).inspect` は `"\"a\".."`）
  - `cover?`・`===`（`r_cover_p`。`srangeCover`）: 端と辞書順で比べる（端のない側は比べない）。String でない値は false
  - `include?`・`member?`（`range_include_internal` → `rb_str_include_range_p`）: 端のない Range は TypeError「cannot determine
    inclusion in beginless/endless ranges」。両端が1文字なら1文字の値を文字の番号で比べ、ほかは要素を順に作って探す
    （`("a".."c").include?("bb")` は false、`cover?` は true）
  - `min`（`range_min`）: 端どうしを比べるだけ（端を含まなくても要素は回さない）。`max`（`range_max`）: 端を含めば端どうしを比べ、
    含まなければ Enumerable#max（要素を順に作って最大のもの。`("9"..."11").max` は `"9"`）
  - `size` は nil（始まりのない Range は TypeError）、`count` は要素の数（端のない Range は Infinity）
  - 要素を順に作るブロックなしのメソッド（`include?`・`count`・端を含まない `max`）は、100万個（`strWalkCap`）を越えたら意味論の対象外
  - ブロックなしの `step` は意味論の対象外（CRuby では ArithmeticSequence でなく Enumerator）。ブロックつきの `step` も対象外
- **`when "a".."m"`**: `RangeLit` に `str` を足し、`harness/ast.rb` が端が String のリテラルの範囲を読む。照合は `cover?` と同じ
  （`frangeCover` が String の Range を `srangeCover` に渡す）
- `Range#==`（`rangeEqB`）は String の端を String#== で比べる

## 証明（`StringRangeLemmas.lean`）

- `StrWalk.vals`: 状態から最後まで渡す文字列の並び
- `walkLoop_inv`・`strUptoO_inv`: 渡す文字列の並び `ss` の `j` 番目でブロックが不変条件を進めれば、`each` は受け手を返して
  `I ss.length` で終わる
- `chr_vals`・`strWalkInit_chr`: 1文字どうしの Range は、文字の番号を1つずつ進めた1文字の文字列（`charSpan`）を渡す
- `num_vals`・`strWalkInit_num`: 数字だけの端の Range は、数を1つずつ進めて始まりの桁数に 0 で埋めた文字列を渡す

## 仕様（`tests/programs/string_range_spec.rb`・`Specs/StringRangeSpec.lean`）

- `letters_walk_call`・`count_nums_walk_call`: 一般形。`(a..b).each` が渡す文字列の並び `ss`（`StrWalk.vals`）について、
  `letters` はそれをつないだ文字列、`count_nums` はその個数を返す（下の2つはこの系）
- `letters_call`: `s = ""; (a..b).each { |ch| s += ch }; s` は、1文字の `a`・`b` について、文字の番号で `a` から `b` までの文字を
  つないだ文字列
- `count_nums_call`: `n = 0; (a..b).each { |t| n += 1 }; n` は、数字だけの `a`・`b`（両方が1文字ではない）について
  `max 0 (b の値 - a の値 + 1)`

## 差分テスト

- `tests/programs/string_range.rb`: `succ`・`each`・`to_a`・`first(n)`・`last(n)`・`min`・`max`・`include?`・`cover?`・`===`・`==`・
  `inspect`・`map`・`each_with_index`・`each_slice`・`reverse_each`・`inject`・`count`・`upto`・`when` の範囲・例外。CRuby・Spinel・
  意味論で一致する
- `tests/programs/spinel_bug_string_range.rb`・`reports/2026-12-06-string-range.md`（T30 を新しく立てた）: 端を含まない Range の `min`、
  端のない Range の `count`・`reverse_each`、`("a"..1)` の例外が Spinel だけ違う

## 対象にしなかったもの

- String の Range の `step`（ブロックつき・なし）と `%`、ブロックなしで2つ目の引数を渡す `String#upto`
- `cover?` に Range を渡す形、`min`・`max` にブロックや引数を渡す形
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`（段階117 から残るもの）
