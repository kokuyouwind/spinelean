# 段階131: reverse_each の Enumerator を reverse_each で包んだ Enumerator の next（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、直前の段の次の候補のうち推奨順の1つめ
「`reverse_each` を `reverse_each` で包む形（`n.times.reverse_each.reverse_each`）」を選んだ。意味論は変えていない。
凍結した主張も変えていない。

## 内側と外側の `%r` を両方守る

`reverse_each` の Enumerator の `reverse_each` は、呼び出しの時点のヒープの末尾（番地 `L`）に値を集める配列 `%r` を作り、
中の `%each_pack` に「`%r` に値を足す」ブロックを渡す。中もまた `reverse_each` なので、ヒープの長さ `L + 1` の時点で自分の `%r` を
番地 `L + 1` に作る。

これまでの `enumr_reverse_each_stopsL` は、中の `%each_pack` に「呼び出しより後ろの番地はどこでも書き換えてよい」約束
（`PackStopsW` の `W` に `h.length ≤ j` を含める形）を求めていた。この約束では中の `%r` を守れないので、`reverse_each` を
`each_slice` と同じ一般形にした。

- `enumr_reverse_each_stopsG`（`EnumrRevNextLemmas.lean`）: 中の約束を、書き換えてよい番地 `Win`（利用者の `W` と外側の `%r` の番地 `L`
  を含み、ほかは呼び出しより後ろ）と値の関係 `Rin` つきで、ヒープの長さ `L + 1` の前提で受け取る。`enumr_reverse_each_stopsL` はこの系にした
  （主張は同じ）
- `enumr_reverse_each_stopsWL`・`enumr_rev_enumr_packStopsWL`（`EnumrRevRevLemmas.lean`）: 中の約束を長さ `L` ごとに
  「後ろの番地のうち `L` だけを書き換えない」形で受け取る（`enumr_each_slice_stopsL` と同じ前提の形）。中の `reverse_each` の
  `%each_pack` には段階129 の `enumr_rev_enumr_chunkStopsL` がそのまま使える

## `next`

- `times_rev_rev_next`・`times_rev_rev_next_end`: `n.times.reverse_each.reverse_each` の `next` は `i` 番目に `i` を返し、
  最後まで回ったら StopIteration

Spinel のモードの前提は、`reverse_each` が `%j` を長さから減らすので `n.toNat < 2^63 - 1`（これまでの `reverse_each` と同じ）。

## 仕様（`tests/programs/enumerator_rev_rev_next_spec.rb`・`Specs/EnumeratorRevRevNextSpec.lean`）

- `rev_rev_count_call`: `n.times.reverse_each.reverse_each` を `loop` と `next` で最後まで回した回数は `n.toNat`
- `rev_rev_last_call`: 最後まで回したとき最後に返った値は、`0 < n` なら `n - 1`（ひとつの `reverse_each` なら 0 になる）、そうでなければ nil

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- 回数が `2^970` を越える Float の `step`
- 3段以上の `reverse_each`（同じ形で、中の約束を長さごとに渡していけば書ける）
