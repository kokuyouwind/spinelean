# 段階117: 配列の `reverse_each` の Enumerator の `next`・`peek`（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階116 の次の候補の1つ目、段階115 で意味論の対象外にした
「配列の `reverse_each` の Enumerator の `next`」を選んだ。凍結した主張も、既存の補題の主張も変えていない。

## 何が問題だったか

意味論の `next` は Fiber を持たない。`next` のたびに `%each_pack` を最初から回し直し、`@%pos` 番目（0 から）に渡された値で止める
（段階51、`enumrFetchE`）。配列の `each` は「`i` 番目に渡すのは、そのときの配列の `i` 番目」なので、回し直しても Fiber と同じ値になる。

配列の `reverse_each` はそうならない。CRuby の `rb_ary_reverse_each`（array.c）は、Fiber の中で添字 `len` を持ち続ける。

```c
len = RARRAY_LEN(ary);
while (len--) {
    long nlen;
    rb_yield(RARRAY_AREF(ary, len));
    nlen = RARRAY_LEN(ary);
    if (nlen < len) {
        len = nlen;
    }
}
return ary;
```

`next` のあいだに配列が伸びても、Fiber は前の添字から続ける。回し直しは、いまの長さから数え直すので違う値になる
（`a = [1, 2, 3]; e = a.reverse_each; e.next; a << 9; e.next` は CRuby では 2、回し直しでは 3）。そこで段階115 は対象外にした。

## 意味論（`Eval.lean`）

Fiber の添字を Enumerator に覚え、回し直しの位置をそれに合わせる。`enumrFetchE`・`enumrNextE`・`enumrRewindE` は変えていない。

- `enumrRevSyncE`: 配列の `reverse_each` の Enumerator の `%next_ok`（`next`・`peek` が最初に呼ぶ）は、Fiber を1歩進めた添字を求める。
  最後に渡した添字 `p` を `@%rj`（`enumrRevIdx`）に覚え、次に渡す添字を `q = min(p, L) - 1` とする（`L` はいまの長さ。Fiber が
  まだ始まっていなければ `p = L`）。回し直しの `%each_pack` はいまの配列を後ろから回すので、`@%pos` を `L - 1 - q` にすれば
  `ary[q]` で止まる。`q < 0` なら `@%pos` を `L` にして、回し直しが最後まで回る（StopIteration。`result` は配列）ようにする
- Fiber がまだ始まっていないのは、位置 `@%pos` が 0（または nil）で、`peek` で覚えた値がないとき（作った直後か `rewind` の直後）。
  `next` のあとの位置は 1 以上になり、`peek` は `@%has_peek` を立てるので、取り違えない
- 終わった（`@%done`）か `peek` で覚えた値があれば、Fiber は進めない（`enumrFetchE` もそのときは回し直さない）
- `%next_ok` は、この Enumerator では true を、ほかでは nil を返す（`enumrFetchE` は値を捨てる）。`enumrNextOkE` の Enumerator の枝は、
  受け手の Enumerator が true を返したら意味論の対象外にする。`a.reverse_each.with_index` の `next` などは、外側の回し直しが内側の
  配列をいまの長さから回してしまうため
- 段階115 の組（`each_slice`・`each_cons`・chunk 系・`reverse_each`）はそのまま残し、組の枝の中で `reverse_each` を分けた
  （組を増やすと既存の補題の `simp` がそれを評価し直す。段階115 で組を増やして `EndlessAseqLemmas` が壊れた）

Range の `reverse_each` の Enumerator は、段階115 のまま回し直す（Range は変わらない）。

## 証明（`RevNextLemmas.lean`）

- `RevFib h a b p`: 番地 `a` の Enumerator が配列 `b` の `reverse_each` を覚え、Fiber の状態が `p`（`none` はまだ始まっていない、
  `some j` は最後に添字 `j` の要素を渡した）。`revStart p L` は Fiber が次の `len--` の前に持つ添字（`none` なら `L`、`some j` なら
  `min j L`）
- `rev_sync_core`: `%next_ok` は true を返し、Enumerator の欄だけを書き換えて回し直しの位置を合わせる（`RevSynced`）
- `enum_next_u_sync`・`enum_next_end_sync`: 段階85 の `enum_next_u`・段階55 の `enum_next_end_r` の、`%next_ok` が Enumerator 自身の欄を
  書き換えてよい形（旧補題は変えていない）。位置・`peek` の欄のほかの欄（`@%rj`）は変えないことも結論に入れた
- `rev_packSeqR`: 配列の `reverse_each` の Enumerator の `%each_pack` は `xs.reverse` を順に渡す（段階115 の `rev_enum_chunkStopsE` から）
- `rev_next`・`rev_next_end`: `revStart p L = q + 1` なら `next` は `xs[q]` を返して状態を `some q` に進める。0 なら StopIteration
- `arr_reverse_each_fib`: ブロックなしの `Array#reverse_each` が作る Enumerator は、Fiber がまだ始まっていない状態（`RevFib _ _ _ none`）

## 仕様（`tests/programs/reverse_each_next_spec.rb`・`Specs/ReverseEachNextSpec.lean`）

- `read_after_pop_call`: `e = xs.reverse_each; a = e.next; xs.pop; xs.pop; b = e.next; [a, b]` は、`xs = ys ++ [u, v, w]` なら `[w, u]` を
  返し、配列は `ys ++ [u]` になる（2回目の `next` は、Fiber が持つ添字 `L - 1` と新しい長さ `L - 2` の小さい方から続ける）

## 差分テスト

- `tests/programs/reverse_each_next.rb`（配列を書き換えない `next`・`peek`・`rewind`・空の配列・Range・`loop`）は CRuby・Spinel・意味論で一致
- `tests/programs/spinel_bug_reverse_each_next_live_array.rb`・`reverse_each_next_spec.rb`（`next` のあいだに配列を書き換える形）は
  CRuby と意味論が一致し、Spinel だけ違う
- 手元で、長さ 0〜5 の配列に `next`・`peek`・`rewind`・`<<`・`pop`・`shift` をでたらめに並べたプログラム 380 本を CRuby と意味論で
  比べ、すべて一致した（make check には入れていない）
- `a.reverse_each.with_index` の `next` は意味論の対象外（LeanOutOfModel）になることを確かめた

## Spinel

Spinel は Enumerator を作ったときの配列を回す（`next` のあいだに配列を書き換えると違う値になる）。段階51 の
`reports/2026-12-03-enumerator-next-live-array.md`（T19）と同じ原因なので、そこに `reverse_each` の例を足し、回帰用に
`tests/programs/spinel_bug_reverse_each_next_live_array.rb` を置いた。書き換えない形（`reverse_each_next.rb`）は一致する。

## 対象にしなかったもの

- 配列の `reverse_each` の Enumerator を外側から回す Enumerator（`with_index` など）の `next`
- String の Range、回数が `2^970` を越える `ruby_float_step`（段階115 から残るもの）
