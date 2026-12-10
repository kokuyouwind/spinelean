# Hash の each_slice で読み終えた組とまだ読んでいない組の両方を書き換える仕様（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-cons-both.md の次の候補に、「Hash の `each_slice` で、読み終えた組とまだ読んでいない組の両方を
書き換える形」を残した。`each_cons` では `cons_both` で両方の書き換えを1つの定理で言えた。`each_slice` ではこれまで片方ずつだった。

- `slice_tail`（docs/decisions/2026-12-10-hash-slice-mut.md）: まだ読んでいない組だけを書き換える
- `slice_set_break_add`（docs/decisions/2026-12-10-hash-slice-set-break-add.md）: 読み終えた組だけを書き換える

## 決めたこと

- `tests/programs/hash_slice_both.rb` の `slice_both(h, k)` は
  `h.each_slice(k) { |s| x = s[0][0]; h[x] = s[-1][1]; h[x + k] = s[0][1] + s[-1][1] if h.key?(x + k) }; h`。
  1つのブロックの中で、読み終えた組 `j * k`（区切りの最初）と、まだ読んでいない次の区切りの最初の組 `(j + 1) * k` の両方を書き換える。
  満ちていない最後の区切りは `each` が終わってから渡るが、次の区切りの最初のキーがないので新しいキーは足さない（RuntimeError にならない）。
- キーが `0, 1, …, L - 1` の Hash では、区切りに入る値は `gv`（`k` の倍数のキーは1つ前の区切りの最初と最後の和、ほかは元の値）になる。
  読み終えた組の書き換えは区切りに入らないので、`gv` は書き換えた `s[0][0]` の値に左右されない。
  最後の Hash は、区切りの最初のキー `x`（`k` の倍数）が区切りの最後の値 `gv(min(x + k, L) - 1)`、ほかが元の値になる。
- `Specs.HashSliceBoth.slice_both_call` は `cons_both_call` と `slice_set_break_add_min_call` を合わせた形。`hash_each_slice_mutL` の
  読む組の列 `F` は `keyed (gv f K) 0 L`、`j` 個の区切りを渡したあとの値は `stV`。満ちた区切りと満ちていない最後の区切りの
  ブロックは同じ補題（区切り `j` のブロックが `stV j` を `stV (j + 1)` にする）で済ませた。新しい一般の補題は要らなかった
  （区切りの最初と最後の組を取り出す `assocSliceR_ends` を仕様のファイルに足した）。
- 前提は `0 < k ≤ L`。`L < k` のときは区切りの大きさが組の数に抑えられる（`n = L`）ので、`slice_set_break_add_min_call` の `cntV_cap`
  のような読み替えが要る。今回は入れず、`program_output` の例（`{ 0 => 4, 1 => 5 }` と `k = 2` など）で確かめるだけにした。
- 区切りに入る値が Integer に収まること（`∀ j < L, Fits c.mode (gv f K j)`）を前提にした（Spinel モードでは和があふれると例外になる）。

## Spinel との差

固定版の Spinel は回す前の値のまま区切りを作る（既にある下書き `reports/2026-12-10-hash-slice-cons-stale-values.md`、T10）。
`hash_slice_both.rb` は `# spinel-bug:` でその下書きを指す。CRuby と意味論は一致した。

## 次の候補

- Range の繰り返しが終わらない仕様（終わりのない Range の `each` などを break なしで回すと、どの上限でも `.outOfFuel`）
- `slice_both` の `L < k` の場合（区切りが1つで大きさが組の数）を定理に含める
