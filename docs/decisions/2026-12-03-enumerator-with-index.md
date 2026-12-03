# 段階55: ヒープが伸びる Enumerator（`with_index`）の `next`・`peek` の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階54 の「次の候補」の先頭の
「`with_index` で重ねた Enumerator（ヒープが伸びる形の `PackSeq`）」を選んだ。意味論・`harness/ast.rb`・凍結した主張は変えていない
（証明を足しただけ）。Range・Hash の `find`・`any?` と StopIteration#result（`%loop_v`）は次の段階に回した。

## 何が問題だったか

段階53 の `enum_next` などの前提 `PackSeq ms c h a ys` は、次の2つを含んでいた。

1. `%each_pack` が渡す値の列 `ys` はヒープによらない
2. ブロックの前後でヒープが変わらず、`%each_pack` も（ブロックを呼ぶあいだに）ヒープを変えない

`e.with_index(off)` の Enumerator の `%each_pack` は `e.with_index(off) { |x, i| yield [[x, i]] }` を呼び、`with_index` の本体は
`e.%each_pack { |x| y = yield(x, %i); %i += 1; y }` を呼ぶ。値を1つ渡すたびに組の配列 `[x, i]` を**新しく**ヒープの末尾に置き、
その番地を渡すので、1も2も成り立たない。さらに、元の Enumerator `e` から見ると、渡されたブロック（`with_index` の本体）が
ヒープを伸ばす。

## 決めたこと

### `PackSeqR`: 値は「ヒープでの性質」、ヒープは「末尾に足すだけ」

`PackSeqR ms c h a d n R`（`lean/SpinelSem/WithIndexLemmas.lean`）は、値の列の代わりに長さ `n` と性質 `R i H v`（`i` 番目に渡す値 `v` が、
そのときのヒープ `H` で満たすこと）を使う。

- ブロックはヒープの**末尾に足してよい**（`∃ t, s'.heap = s.heap ++ t`）。`%each_pack` もブロックを呼ぶあいだに末尾に足してよい。
  そのため、不変条件 `J` は「ヒープの末尾に足しても保たれる」ことを前提にした（`next` が回し直すときの不変条件はヒープに触れないので満たす）
- ブロックが `break` で抜けるときは、**`%each_pack` を呼んだところより外へ抜ける**こと（`brkOut d` の `d` が呼んだときの積んだ変数の数より小さい）を
  前提にした。`with_index` で重ねると、`%each_pack` の中にブロックを渡した呼び出し（`callBlockO`）が2つ入り、それぞれ自分の深さの
  `brkOut` を受け止めるので、この条件がないと抽象的なブロックの `break` を途中で受け止めうる。`next` の回し直しのブロックの `break` は
  `next` の中（`%each_pack` を呼んだところの外）へ抜けるので満たす
- `d` は呼び出しの深さの余裕。`with_index` で重ねると `%each_pack` → `with_index` → 元の `%each_pack` の3段になるので、`d` が 2 増える。
  `%next_ok` も同じく深さの余裕つきの `NextOkNilD` にした（`d = 0` なら段階53 の `NextOkNil` と同じ: `nextOkNilD_of`）

### 段階53 の `PackSeq` との関係

`PackSeqR` はブロックがヒープを伸ばしてよい分だけ、段階53 の `PackSeq` より**強い**性質（受け入れるブロックが多い）なので、
`PackSeq` から `PackSeqR` は出ない。そこで、段階52〜54 で `PackSeq` を示した配列・Range・Integer（`times`・`upto`・`downto`）・String（`each_char`）の
Enumerator について、`PackSeqR`（値は `seqR ys`: `i` 番目は `ys[i]`）を同じ形で示し直した（`arr_packSeqR`・`range_packSeqR`・`seq_enum_pack_r` と
`*_enum_srcR`）。段階53 の `enum_next` などの主張と証明は変えずに残した。新しい `enum_next_r` などは、これらの Enumerator にも `with_index` で
重ねた Enumerator にも使える一般化で、返す値が `R i (st.heap ++ t)` を満たすこと（`seqR` なら `ys[i]` そのもの）と、ヒープが末尾に `t` を
足したうえで Enumerator の番地だけを書き換えることを示す。

## 証明したもの

| 定理 | 内容 |
| --- | --- |
| `enum_next_r`・`enum_next_end_r`・`enum_peek_r`・`enum_peek_end_r` | `PackSeqR`・`NextOkNilD` を前提にした `next`・`peek` の一般の仕様（`enum_scan_r`・`enum_scan_end_r` が中心）。`peek` で覚えた値・終わった印・`rewind` は段階53 の `enum_next_peeked`・`enum_next_done`・`enum_rewind` がそのまま使える |
| `arr_packSeqR`・`range_packSeqR`・`times_packSeqR`・`upto_packSeqR`・`downto_packSeqR`・`char_packSeqR` | 値の列がヒープによらない Enumerator の `PackSeqR`（ブロックがヒープを伸ばしてよい形） |
| `wi_packSeqR`・`wi_nextOkNil`・`wi_enum_src` | 元の Enumerator が `PackSeqR`（深さ `d`、値 `R0`。`R0` はヒープの末尾に足しても保たれる）と `NextOkNilD` を満たし、添字 `off + j` が整数のモードに収まるなら、`with_index(off)` の Enumerator は深さ `d + 2` で両方を満たす。`i` 番目の値は、ヒープの新しい番地の配列 `[x, off + i]`（`x` は元の Enumerator の `i` 番目。`wiR`） |
| `with_index_enumr` | ブロックなしの `e.with_index(off)` は、ヒープの末尾に、`e` の `with_index` を覚えた位置 0 の Enumerator を作る |
| `Specs.EnumWithIndex.weighted_sum_call` | `tests/programs/enum_with_index.rb` の `weighted_sum`（`xs.each.with_index(1)` を `next` で最後まで回し `pair[0] * pair[1]` を足す）は、どんな Integer の配列でも `xs[0]*1 + xs[1]*2 + ...` を返し、出力を変えない |

`with_index` の証明は、`%each_pack`（外）→ `with_index` → `%each_pack`（元）の3段の呼び出しと、2段の `yield`（元の Enumerator が呼ぶ
`with_index` のブロック → 外の `%each_pack` のブロック → `next` の回し直しのブロック）で、積んだ変数（`frames`）がどう積まれて戻るかを
不変条件 `J'`（積んだ変数の先頭2つが `with_index` の本体と外の `%each_pack` の変数で、残りについて元の不変条件 `J`）で追った。

## まだないもの（次の候補）

ブロックなしの `xs.each_with_index`（組み込みの配列の Enumerable の本体が作る Enumerator。`each_with_index` の組み込みの繰り返しで組の配列を作る）
の `PackSeqR`、値を使う位置の `loop`（`%loop_v`、StopIteration#result が要る）、ブロックを覚える Enumerator（`chunk { }.each`）、組み込みの Range・Hash の
`find`・`any?`、Float の比較の推移律。
