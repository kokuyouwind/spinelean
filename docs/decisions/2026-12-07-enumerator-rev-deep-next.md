# 段階132: reverse_each を何段でも重ねた Enumerator の next（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、直前の段の次の候補のうち推奨順の1つめ
「3段以上の `reverse_each`」を選んだ。3段だけを書くのではなく、段数 `m` についての帰納法で何段でも扱える形にした。
意味論は変えていない。凍結した主張も変えていない。

## 段数についての帰納法

`reverse_each` の段は、呼び出しの時点のヒープの末尾に値を集める配列 `%r` を作る。`m` 段重ねると、外から順に番地
`L, L + 1, …, L + m - 1` に `%r` ができる。外の段のブロックは自分の `%r` を書き換え、中の段にそのブロックを渡すので、
中の段の約束は「書き換えてよい番地に外の段の `%r` を足し、自分より内側の `%r` は含まない」形になる。

- `RevChain h n m d`（`EnumrRevDeepLemmas.lean`）: 番地 `d` の Enumerator が `n.times` の Enumerator を `reverse_each` で `m` 段包んだもの。
  中の Enumerator の番地は外のものより小さい（ヒープが伸びても保たれることを示すため）
- `revChain_chunkStopsL`: `m` 段の `%each_pack` は、ヒープの長さ `L` から呼び、書き換えてよい番地 `W` が呼び出しより後ろにあって
  `L` から `m` 個の番地を含まなければ、`revIter m (timesVals n)`（`m` 回並べ直した列）を順にブロックに渡す。
  1段ぶんは前の段の一般形 `enumr_reverse_each_stopsG` に、中の約束の `W` として「`W` か `L`」を渡す
- `revChain_packSeqR`・`revChain_nextOkNil`・`revChain_restartable`: `next` の前提（深さ `2m`）
- `times_revN_next`・`times_revN_next_end`: `m + 1` 段の `next` は `i` 番目に、`m + 1` が偶数なら `i`、奇数なら `n - 1 - i` を返し、
  最後まで回ったら StopIteration

前の段の `times_rev_next`（1段）と `times_rev_rev_next`（2段）は、この一般形の `m = 0`・`m = 1` にあたる。主張はそのまま残した。

Spinel のモードの前提は、これまでの `reverse_each` と同じ `n.toNat < 2^63 - 1`。

## 仕様（`tests/programs/enumerator_rev_deep_next_spec.rb`・`Specs/EnumeratorRevDeepNextSpec.lean`）

`n.times.reverse_each.reverse_each.reverse_each` を `loop` と `next` で回す。

- `rev3_count_call`: 最後まで回した回数は `n.toNat`
- `rev3_last_call`・`rev3_last_pos`: 最後に返った値は、`0 < n` なら 0（2段なら `n - 1`）、そうでなければ nil

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- `n.times` 以外を一番内側にした `reverse_each` の重ね（配列や Range の Enumerator。`RevChain` の `m = 0` の場合を足せば同じ形で書ける）
- with_index の Enumerator の `each`（`%with_index_each`）の一般の仕様
