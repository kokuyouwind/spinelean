# ブロックが受け手の Hash を書き換える Hash の each_slice（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-cons-rewrite.md で、Hash の `each_cons` の補題を、読む組の列を利用者のブロックの不変条件で言う形
（`hash_each_cons_mut`）にした。その次の候補が、Hash の `each_slice` も同じ形にして、満ちていない最後の区切りで受け手の Hash に書く形を
扱うことだった。

CRuby の Hash の `each_slice` は `Enumerable#each_slice`（`enum_each_slice`）で、区切りの大きさを `limit_by_enum_size` で受け手の
`size` に抑え、組を `Hash#each` で集める。満ちた区切りは `each` の中で渡し、満ちていない最後の区切りは `each` が終わってから渡す。
なので満ちた区切りのブロックが受け手に新しいキーを足すと RuntimeError になり、最後の区切りのブロックなら足せる。

意味論の Hash の `each_slice` は Enumerable の本体（`hashEachSliceBody`）で、区切りを組み立てるブロックを `%each_assoc` に渡し、
回し終えて「動いている `each` の数」を戻してから最後の区切りを渡す（docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。
`%each_assoc` は組を回すたびにそのときのヒープから読む。なので意味論は CRuby と同じ動きをし、変えていない。

## 決めたこと

- 一般の補題 `hash_each_slice_mut` を新しいファイル `HashSliceMutLemmas.lean` に足した。`hash_each_cons_mut` と同じく、読む組の列 `F` を
  前もって与え、利用者のブロックの不変条件 `J` が Hash の中身を言う。前提は、`j = i / n` 個の区切りを渡したあとの Hash の `i` 番目の
  組が `F[i]`（`hread`）。満ちた区切りは `J j` の状態で渡し（`hY`）、満ちていない最後の区切りは `J (F.length / n)` の状態の
  `each` の数を1つ戻した状態で渡す（`hYl`）。なので最後の区切りのブロックが新しいキーを足す仕様を言える。区切りの大きさは、
  `hash_each_slice_stopsETXI_lim` と同じく、引数 `N` を受け手の組の数で抑えた `n` で言う
- これまでの `hash_each_slice_stopsETXI_lim` は書き直さず残した。`J` に「回している最中」を足して `hash_each_slice_mut` の系にも
  できるが、最後の区切りの扱いが違う（`HashIterAt` の数が 0 になる）ので、証明の書き直しは見送った
- 仕様の例 `tests/programs/hash_slice_tail.rb` の `slice_tail(h, k)`。満ちた区切りは次の区切りの最初の組の値を区切りの最初の組の値に
  書き換え（`k` の倍数のキーの値がみな最初の値になる）、満ちていない最後の区切りは新しいキー `(L / k + 1) * k` に区切りの大きさを足す

## Spinel との差

Spinel は Hash の `each_slice` で回す前の値で組を作り（reports/2026-12-10-hash-slice-cons-stale-values.md、束 T10）、回している最中に
新しいキーを足しても RuntimeError にしない（reports/2026-12-01-hash-map-add-key.md、束 T10）。どちらも下書き済みなので、
テストプログラムに `# spinel-bug:` の注釈をつけた。

## 次の候補

- `hash_each_slice_stopsETXI_lim` を `hash_each_slice_mut` の系として証明し直す
- 満ちた区切りのブロックが新しいキーを足して RuntimeError になる形の仕様（今の例は組の数が `k` より少ないときに RuntimeError になる
  ことをテストプログラムで見るだけ）
