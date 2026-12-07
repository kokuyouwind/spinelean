# `with_index(o)` の Enumerator を `reverse_each` で包んで回す形（2026-12-08）

## 背景

Enumerator の `reverse_each { ... }` の一般の仕様（`enumr_reverse_each_stopsGEM`）は、中の Enumerator の `%each_pack` が渡す値が
決まった列（`seqR ys`）のときしか使えなかった。`with_index(o)` の Enumerator は値を渡すたびに新しい組の配列 `[x, o + i]` を
ヒープの末尾に置くので、渡す値（組の配列の番地）は回す前には決まらない。そのため `xs.each.with_index(1).reverse_each { |x, i| ... }`
の仕様が書けなかった（docs/decisions/2026-12-08-ewi-each-stops.md の次の候補）。

## 決めたこと

- `EnumrRevNextLemmas.lean` の一般形を、渡す値をヒープの関係で言う形 `enumr_reverse_each_stopsGH` に広げた。中が渡した `n` 個の値を
  後ろから渡し、`i` 回目の値について言えるのは、中の値の関係 `Rin` から従い、中や利用者のブロックが書き換えてよい番地 `Win` の
  書き換えとヒープの末尾への追加で崩れない関係 `Rout` である（`revR n Rout`）。集める途中の不変条件を「`%r` の中身は決まった列の
  先頭」から「`%r` の中身 `vs` のそれぞれが `Rout` を満たす」に変えただけで、組み立ては同じ。既存の `enumr_reverse_each_stopsGEM` は
  `Rout := seqR ys` とした系として残した（主張は変えていない）
- 新しい `WiRevEachLemmas.lean`:
  - `chunkStopsE_rebase`: 呼ぶときのヒープを起点に取り直す（`with_index` の組の番地の下限を、`reverse_each` が `%r` を置いたあとの
    ヒープの長さ `L + 1` にするため）
  - `wiPairR`: `i` 番目の値は番地 `lo` 以上の配列 `[xs[i], o + i]`。`lo` より前しか書き換えないなら崩れない（`wiPairR_stab`）
  - `arr_wi_reverse_each_stopsE`: 配列の `each` の Enumerator の `with_index(o)` の Enumerator を `reverse_each { ... }` で回すと、
    `i` 回目に組 `[xs[n - 1 - i], o + (n - 1 - i)]` を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。ブロックが
    書き換えてよい番地は、呼び出しより後ろで、`reverse_each` を呼んだときのヒープの長さ `L` より前に限る（組の配列は `L + 1` 以上）

仕様の例として `tests/programs/rev_wi_rev_each.rb` と `Specs/WiRevEach.lean` を足した（`wi_rev_down_call`。後ろから `x * i` を足し、
添字が `m` を下回ったら `raise IndexError` で抜け、`rescue IndexError` に来る）。意味論は変えていない。

## Spinel との差

固定した版の Spinel は `Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（`unsupported call ... reverse_each`）。
`tests/programs/rev_wi_rev_each.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- 一番内側を Range や `n.times` にした `with_index(o).reverse_each`（`range_wi_chunkStopsE` に当たる補題を足せば同じ組み立て）
- ブロックなしの `each_with_index` の Enumerator を `reverse_each` で包む形（`ewiR` の組を `wiPairR` と同じく扱う）
