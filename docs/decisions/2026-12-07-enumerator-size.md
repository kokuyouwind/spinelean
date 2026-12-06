# 段階123: ArithmeticSequence でない Enumerator の `size`（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階122 の次の候補の1つ目「`step` の Enumerator の `size`」を
選んだ。String の Range の `step` の Enumerator だけでなく、意味論が作る ArithmeticSequence でない Enumerator（`each`・`map`・
`each_slice`・`times`・`with_index` など、`enumrKinds` の全部）の `size` をまとめて入れた。それまでは段階81 から、`Enumerator#size` は
ArithmeticSequence でなければ意味論の対象外だった。凍結した主張は変えていない。

## CRuby 4.0.4 の `Enumerator#size`

`enumerator_size`（enumerator.c）は、Enumerator を作ったメソッドが `RETURN_SIZED_ENUMERATOR` で渡した大きさの関数を、`size` を
呼んだ時点の受け手で呼ぶ。関数を渡さない Enumerator（`RETURN_ENUMERATOR`・`enumerator_block_call` のもの）は nil。
ソースは ruby v4.0.4 の range.c・enum.c・numeric.c・enumerator.c で確かめた。

| 覚えたメソッド | 大きさの関数 | 値 |
| --- | --- | --- |
| Array の `each`・`map`・`select`・`reject`・`reverse_each` など | `ary_enum_length` ほか、Enumerable の本体は `enum_size` | 呼んだ時点の長さ |
| Hash の `each`・`map` など | `hash_enum_size`・`enum_size` | 呼んだ時点の組の数 |
| Range の `each`・`map` など | `range_enum_size`（`range_size`） | `Range#size`（始まりが Integer で終わりが数なら個数、終わりがなければ Infinity、始まりが nil・Float なら TypeError、String なら nil） |
| Range の `reverse_each` | `range_enum_reverse_size`（`range_reverse_size`） | 終わりが nil なら TypeError、始まりが Integer なら `range_size`、始まりが nil で終わりが Integer なら Infinity、始まりが Float なら TypeError（終わりのクラスの名前）、String なら nil |
| `with_index`・`each_with_index`（Enumerator の） | `enumerator_enum_size` | 元の Enumerator の `size` |
| `each_slice(n)` | `enum_each_slice_size` | 受け手の数が nil なら nil、Infinity ならそのまま、ほかは `(数 + n - 1) / n` |
| `each_cons(n)` | `enum_each_cons_size` | 受け手の数が nil なら nil、ほかは `数 + 1 - n` を 0 で押さえたもの |
| `Integer#times` | `int_dotimes_size` | 負なら 0、ほかは受け手 |
| `Integer#upto(e)`・`downto(e)` | `int_upto_size`・`int_downto_size` | 端の差 + 1 を 0 で押さえたもの |
| `String#each_char` | `rb_str_each_char_size` | 文字の数 |
| `String#upto`・chunk・chunk_while・slice_when・String の Range の `step`・`%` | なし | nil |

## 意味論（`Eval.lean` の `enumrSizeE`）

- `Enumerator#size` の本体を、ArithmeticSequence なら段階81 の `%aseq_size`、ほかは `enumrPlainSizeE` にした
- `enumrPlainSizeE` は覚えたメソッドの名前（`@%meth`）で上の表のとおりに分ける。受け手の数（`enumrRecvSizeE`）は受け手の `size` を
  呼ぶ。意味論で Enumerator の受け手になるのは Array・Range・Hash・Enumerator（と `times` などの Integer、`each_char`・`upto` の
  String）だけで、ファイルで定義したクラスの Enumerable の本体はブロックなしで Enumerator を作らない（意味論の対象外）。
  受け手が Array・Range・Hash・Enumerator でなければ念のため意味論の対象外にした
- 受け手の `size` は呼んだ時点で読むので、Enumerator を作ったあとに配列を書き換えれば書き換えたあとの数になる（CRuby と同じ）
- `upto`・`downto` の端が Integer でない形と、`each_slice` の受け手の数が Infinity でない Float の形は意味論の対象外
  （意味論の Enumerator の受け手では起きない）
- Range の `reverse_each` は `range_reverse_size` の写し `rangeRevSizeE`。例外の文の中のクラスの名前は、端になりうる Integer・Float・
  NilClass・String だけを書き分ける
- `size` の値に Infinity が要るので `floatInfE`（`1.0 / 0`、段階84 の `%aseq_size` と同じ式）を名前にした

## 証明（`EnumrSizeLemmas.lean`）

- `enumr_size_plain`: ArithmeticSequence でない Enumerator の `size` は、本体 `enumrPlainSizeE` を self だけの環境で評価した値
  （覚えたメソッドの名前ごとの補題はこの当てはめ）。`case` の枝を選ぶ段は `caseSelect` の値を前提に渡す（具体的な名前なら `rfl`）
- `enumr_size_arr`: 配列が受け手で、名前がどの特別な枝にも当たらない（`each`・`map`・`select` など）なら、呼んだ時点の配列の長さ
- `enumr_slice_size_arr`・`enumr_cons_size_arr`: `each_slice(n)` は長さ `L` から `(L + (n - 1)).fdiv n`、`each_cons(n)` は
  `max (L + (1 - n)) 0`（Spinel モードでは途中の値が int64 に収まる前提）
- `enumr_times_size`・`enumr_nil_size`: `n.times` は `max n 0`、chunk・chunk_while・slice_when・String の Range の `step` は nil
- `arr_each_slice_enumr`・`arr_each_cons_enumr`: ブロックなしの `xs.each_slice(n)`・`xs.each_cons(n)`（`0 < n < 2^62`）は、ヒープの末尾に
  メソッドの名前と `n` を覚えた Enumerator を作る

## 仕様（`tests/programs/enumerator_size_spec.rb`・`Specs/EnumeratorSizeSpec.lean`）

- `grown_size_call`: `e = xs.map; xs.push(x); e.size` は `push` したあとの長さ `xs.length + 1`（作ったあとの書き換えを数える）
- `slices_call`: `xs.each_slice(n).size` は長さを `n` で割って切り上げた数（`(L + n - 1) / n`）
- `windows_call`: `xs.each_cons(n).size` は `max (L + 1 - n) 0`

## 差分テスト

- `tests/programs/enumerator_size.rb`: Array・Hash・Range・Integer・String の Enumerator の `size`、`each_slice`・`each_cons`、chunk 系、
  String の Range の `step`、ArithmeticSequence の `each_slice`・`with_index`。CRuby・Spinel・意味論で一致する
- `tests/programs/enumerator_size_more.rb`（`spinel-refuses`）: Spinel がコンパイルを断る `with_index` に続く呼び出しと Range の
  `reverse_each` を含むもの。作ったあとに配列を書き換える形、端のない Range、TypeError になる形
- `tests/programs/spinel_bug_enumerator_size_snapshot.rb`・`reports/2026-12-07-enumerator-size-snapshot.md`（T19）: Spinel は配列の
  Enumerator の `size` に作ったときの長さを返す
- `tests/programs/spinel_bug_endless_range_enumerator.rb`・`reports/2026-12-07-endless-range-enumerator.md`（T29）: Spinel は
  `(1..).each_slice(2).size` が nil、`(1..).map` が NoMethodError、`(..5).each` を作るときに TypeError

## 対象にしなかったもの

- Enumerator を受け手にした Enumerable の本体のブロックなしの呼び出し（`3.times.each_slice(2)`・`e.map` など）。Enumerator を
  作らず意味論の対象外のまま（Enumerator の `with_index`・`each_with_index` は段階51 から自分のメソッドで Enumerator を作る）
- Integer の Range の `size` そのもの（`(1..5).size`）。`evalSend` に枝を足すと `BuiltinLemmas` の `simp [evalSend]` が whnf の上限に
  当たったので、Enumerator の `size` の中では端がどちらも Integer なら同じ数の `count` を呼ぶ（`enumrRangeSizeE`）

- Enumerator の `inspect`
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`（段階117 から残るもの）
