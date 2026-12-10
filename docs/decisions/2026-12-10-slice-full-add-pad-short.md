# each_slice を回し切ったあとの Hash と、k より短い配列を伸ばす each_slice の仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-set-break-add.md と docs/decisions/2026-12-10-array-slice-pad-last.md で、次の候補を2つ残した。

- Hash の `each_slice` を `break` せずに回し切ったあとも新しいキーを足せることを、`slice_set_break_add` と同じ形で言う仕様
- 要素が `k` 個より少ない配列で、大きさを抑えた区切り（`sliceCap`）が受け手を伸ばす形の仕様

## 決めたこと

- `Specs.HashSliceSetBreakAdd.slice_set_break_add_min_call`: `slice_set_break_add(h, k, m)` を `m` の大きさによらず言う仕様。
  区切りの数 `sliceLen L k` と `m` の小さいほう `M` を返し、前から `M` 個の区切りの最初のキーを書き換え、キー `-1` に `M` を足す。
  回し切る場合は `hash_each_slice_mutL` の成功の場合で、割り切れれば `each` のあとに数を戻した状態（`hashIterSet (· - 1)`）、割り切れ
  なければ満ちていない最後の区切りが数を戻したあとで渡るので、その状態がそのまま終わりの状態になる。証明の中の不変条件 `J` は
  「`j ≤ L / n` なら数が 1、そうでなければ 0」とし、終わり方4通り（回し切る2通り・`break` 2通り）を `callBlockO` の結果1つにそろえて
  から `h[-1] = c` の部分を1回だけ書いた。
- 前の `slice_set_break_add_call`（`m * k < L`）は主張を変えずにこの定理の系にし、回し切る場合の `slice_set_full_add_call`
  （`L ≤ m * k`、区切りの数 `sliceLen L k` を返す）も系として足した。
- 要素が `k` 個より少ない Hash の区切りの大きさは要素の数 `L` になる。区切りは1つなので、`M ≤ 1` 個の区切りの書き換えは大きさで
  言い換えても同じ（`cntV_cap`）。前の証明の「`m = 0` で戻す」はこれに置き換えた。
- `Specs.ArraySlicePadLast.pad_last_short_call`: `2 ≤ L < k` の配列で `pad_last(xs, k)` は 2 を返し、配列は 0 を2つ足したものになる。
  区切りの大きさは `L` に抑えられ、唯一の満ちた区切り（長さ `L < k`）が 0 を足し、足した 0 が満ちていない最後の区切りとして
  `each` のあとで渡ってもう一度 0 を足す（`eachSliceO_growL` に `N = 1`）。区切りのブロックの補題 `hblk` は、配列の中身を引数にとる形
  にして2回の呼び出しで使った。`sliceCap_of_lt` を足した。
- `L = 1` だと区切りの大きさが 1 で、どの区切りも満ちたまま 0 を足し続けるので終わらない。前提 `2 ≤ L` で除き、テストプログラムに
  コメントで残した（CRuby でも終わらない）。
- テストプログラムに、Hash で割り切れて回し切る例・要素が `k` 個より少ない例、配列で長さ 3 の配列に `k = 5` の例を足した。

## Spinel との差

Hash の例は CRuby・Spinel・意味論が一致した。配列の例は既存の下書き `reports/2026-12-10-array-slice-grow.md`（Spinel は区切りの
大きさを抑えない）のとおりで、新しい差はない。

## 次の候補

- `L = 1` の配列で `pad_last` が終わらない（fuel を使い切る）ことの仕様
- each_cons で同じ形（回し切ったあとに新しいキーを足す、短い配列を伸ばす）
