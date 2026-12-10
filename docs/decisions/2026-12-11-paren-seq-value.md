# 括弧の中の文の並びの値と、slice_both の組が k より少ない場合（2026-12-11）

## 背景

docs/decisions/2026-12-11-do-while-value.md の次の候補に、2つを残した。

- `slice_both` の仕様 `slice_both_call` が `K ≤ L`（区切りの幅が Hash の組の数以下）を前提にしていた。
- `spinel-sem lean-src` が式の位置の文の並び（`.seq`）を書けるようになったので、`x = (a; b)` の値を使う仕様の例を作る。

## 決めたこと

- `slice_both_call_all` を足し、`K ≤ L` の代わりに `K < 2^62`（ブロックの `x + k` が Integer に収まる）を前提にする。
  `each_slice(K)` は組が `K` より少ない（`0 < L < K`）と幅 `L` の区切りを1つ渡す（`hash_each_slice_mutL` の `n`）。
  この場合も区切りは組 `0`〜`L - 1` で、幅 `K` で数えた区切り（番号 0）と同じなので、ブロックの1回の補題 `hblk` をそのまま使う。
  `L = 0` なら区切りはない。もとの `slice_both_call` は系として残す（`K ≤ L < 2^62` から `K < 2^62`）。
  `K > L` の形を言い直した `slice_both_call_short`（最初のキー `0` が最後の値 `f (L - 1)` になり、ほかは変わらない）も足す。
- 仕様の例 `tests/programs/paren_seq_value.rb`。
  - `sq_next(n)`: `x = (y = n + 1; y * y)`。括弧の中で代入した `y` を外で使う。`(n + 1) * (n + 1)` を返す（`sq_next_call`）。
  - `tri2(n)`: `r = (s = 0; i = 0; while i < n; i += 1; s += i; end; s * 2)`。`n * (n + 1)` を返す（`tri2_call`）。
    `Env.set` は鍵を先頭へ移すので、繰り返しに入る前（`i` が先頭）と1回目のあと（`s` が先頭）で並びが違う。不変条件で両方を許す。
  - `pick(n)`: `q = (n > 2 ? (u = n; u * 10) : (u = -n; u)); q + u`。`2 < n` なら `11 * n`、ほかは `-2 * n`（`pick_call`）。
- 意味論と `spinel-sem lean-src` は変えない（docs/decisions/2026-12-11-do-while-value.md の変更で読めていた）。
- `hash_slice_both.rb` に組が `k` より少ない例を足した。空の Hash `{}` を同じプログラムの別の呼び出しに渡すと Spinel は
  NoMethodError で止まる（単独なら動く）。Hash の要素の型の推論の問題らしいが、ここでは追わず、例から外した。
