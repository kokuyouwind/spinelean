# 段階54: Integer・String の Enumerator と、組み込みの Array の find・any? の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階53 の「次の候補」から、
Integer・String の Enumerator が `next`・`peek`・`rewind` の一般の仕様の前提を満たすことと、組み込みの Array の `find`・`any?` の
一般の仕様を選んだ。意味論・`harness/ast.rb`・凍結した主張は変えていない（証明を足しただけ）。

## 証明したもの

### Integer・String の Enumerator（`lean/SpinelSem/EnumPrimLemmas.lean`）

段階53 の `enum_next` などは、`%each_pack` が値の列を渡すこと（`PackSeq`）と `%next_ok` が nil を返すこと（`NextOkNil`）を前提にしている。
Integer の `times`・`upto`・`downto` と String の `each_char` の Enumerator について、その前提と、ブロックなしの呼び出しが位置 0 の
Enumerator を作ることを示した。

| 覚えたメソッド | 値の列 | Enumerator を作る | 前提（`EnumObj` から） |
| --- | --- | --- | --- |
| `n.times` | `0, 1, ..., n-1`（`timesVals n`） | `times_enumr` | `times_enum_src` |
| `n.upto(m)` | `n, n+1, ..., m`（`rangeVals n m false`） | `upto_enumr` | `upto_enum_src` |
| `n.downto(m)` | `n, n-1, ..., m`（`downVals n m`） | `downto_enumr` | `downto_enum_src` |
| `s.each_char` | 1文字の String の列（`charVals s`） | `each_char_enumr` | `each_char_enum_src` |

- 覚えたメソッドごとの違いは小さいので、`seq_enum_pack_stops` に共通の部分をまとめた。違いは「`enumrKinds` の何番目か」と
  「覚えたメソッドの呼び出しが組み込みの繰り返し `blockLoop` になること」だけで、どれも `rfl` で示せる
- `blockLoop_seq_stops` は、段階53 の Range 用の `blockLoop_range_stops` を「`i` 回目が値の列の `i` 番目」の形に一般にしたもの
- `%next_ok` は、レシーバが Enumerator・Hash・配列でなければ nil（`plain_nextOkNil`。Range もこれで示せる）
- 例: `tests/programs/enum_prim_next.rb` の `char_count`（`s.each_char` の Enumerator を `next` で最後まで回して数える）は、どんな
  文字列でも文字の数を返し、`down_sum`（`hi.downto(lo)` の Enumerator を `next` で回して足す）は `hi, hi-1, ..., lo` の和を返す
  （`Specs/EnumPrimNext.lean` の `char_count_call`・`down_sum_call`）

### 組み込みの Array の find・any?（`lean/SpinelSem/ArrFindLemmas.lean`）

段階45・46 の `enum_find_call`・`enum_any_call` は `include Enumerable` したクラス（Ruby で書いた `each`）の形だった。組み込みの
Array でも同じ Enumerable の本体が動くが、本体の `self.each { ... }` は組み込みの `Array#each`（`blockSendO`）になる。段階50 の
`each_arr_stops`（途中で止まる組み込みの `each`）を使って、同じ形の仕様を示した。

- `arr_find_call`: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find` は `q x` が真になる最初の要素（なければ nil）を返し、
  状態を変えない
- `arr_any_call`: 同じ前提で、`any?` は `q x` が真になる要素があるかを返す
- ブロックの前提は「メソッドを呼んだ時点の積んだ変数（`frames`）とヒープ」の状態についてだけにした。`yield` で呼ぶブロック
  （`yieldBlkO`）は積んだ変数を読み書きするので、どの状態でも同じ値を返すとは言えないため（段階45 の `enum_find_call` は
  どの状態でもの形で、ScoreCard ではブロックを抽象的に置いていた）
- 例: `tests/programs/arr_find_any.rb` の `first_over`（`xs.find { |x| x > t }`）と `any_over`（`xs.any? { |x| x > t }`）は、
  どんな Integer の配列でも、`t` より大きい最初の要素（なければ nil）・`t` より大きい要素があるか、を返す
  （`Specs/ArrFindAny.lean` の `first_over_call`・`any_over_call`。ブロックの値は `gt_block`）

## 決めたこと

- **`with_index` で重ねた Enumerator は次の段階に回す**: `e.with_index(off)` の Enumerator の `%each_pack` は、値と添字の組を
  **毎回新しい配列** `[x, i]` にして渡す（`yield [[x, i]]`）。配列はヒープに置くので、値を1つ渡すたびにヒープが伸び、`next` は
  回し直すたびに組の配列を作り直す。段階53 の `PackSeq` は「ブロックの前後でヒープが変わらない」「値の列はヒープによらない」を
  前提にしているので、そのままでは当てはまらない。`each_with_index` の Enumerator（配列・Range）も同じ。
  当てはめるには、`PackSeq` を「ヒープの末尾に足すだけ（前の番地は変えない）」形に広げ、配列・Range・Integer・String の
  `PackSeq` と `enum_scan` から `enum_peek_end` までをその形で示し直す必要がある。大きくなるので、ここでは前提が要ることを確かめて止めた
- **Integer の範囲**: `times`・`downto`・`each_char` の値の列の長さは `Nat`（`Int.toNat` など）で表し、繰り返しの上限（`c.fuel`）より
  短いことを前提にした（段階53 の Range と同じ）

## まだないもの（次の候補）

`with_index`・`each_with_index` で重ねた Enumerator（上のとおり、ヒープが伸びる形の `PackSeq` が要る）、値を使う位置の `loop`
（`%loop_v`、StopIteration#result が要る）、ブロックを覚える Enumerator（`chunk { }.each`）、組み込みの Range・Hash の `find`・`any?`、
Float の比較の推移律。
