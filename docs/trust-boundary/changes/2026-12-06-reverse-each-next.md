# 段階117: 配列の `reverse_each` の Enumerator の `next`・`peek`

docs/decisions/2026-12-06-reverse-each-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`rev_sync_core`** | 配列の `reverse_each` の Enumerator の `%next_ok` は true を返し、Enumerator の欄だけを書き換えて、回し直しの位置 `@%pos` を Fiber の添字 `q = min(p, L) - 1` の要素で止まる位置に合わせる（`RevNextLemmas.lean`） |
| **`enum_next_u_sync`**・**`enum_next_end_sync`** | `enum_next_u`・`enum_next_end_r` の、`%next_ok` が Enumerator 自身の欄を書き換えてよい形。位置と `peek` の欄のほかは変えない（`RevNextLemmas.lean`） |
| **`rev_packSeqR`** | 配列の `reverse_each` の Enumerator の `%each_pack` は `xs.reverse` を順に渡す（`PackSeqR`。`RevNextLemmas.lean`） |
| **`rev_next`**・**`rev_next_end`** | Fiber の状態 `p` といまの長さ `L` で `revStart p L = q + 1` なら `next` は `xs[q]` を返して状態を `some q` に進め、0 なら StopIteration（`RevNextLemmas.lean`） |
| **`arr_reverse_each_fib`** | ブロックなしの `Array#reverse_each` が作る Enumerator は、Fiber がまだ始まっていない状態（`RevNextLemmas.lean`） |
| **`read_after_pop_call`** | `e = xs.reverse_each; a = e.next; xs.pop; xs.pop; b = e.next; [a, b]` は `xs = ys ++ [u, v, w]` なら `[w, u]`、配列は `ys ++ [u]`（`Specs/ReverseEachNextSpec.lean`、`tests/programs/reverse_each_next_spec.rb`） |

## 主張の変更

変えていない（凍結した主張も、既存の補題の主張も）。`enum_next_u`・`enum_next_end_r` には手を入れず、`%next_ok` が欄を書き換える形を
別の補題として足した。

## 意味論の範囲

- 配列の `reverse_each` の Enumerator の `next`・`peek` を意味論に入れた（段階115 では対象外）。`%next_ok`（`enumrRevSyncE`）が CRuby の
  Fiber の中の `rb_ary_reverse_each` の添字を `@%rj` に覚え、回し直しの位置を合わせる。`enumrFetchE`・`enumrNextE`・`enumrRewindE` は
  変えていない
- `%next_ok` はこの Enumerator では true、ほかでは nil を返す。`enumrNextOkE` の Enumerator の枝は true を見て、配列の `reverse_each` の
  Enumerator を外側から回す Enumerator（`a.reverse_each.with_index` など）の `next` を意味論の対象外にする
- テストプログラム: `reverse_each_next.rb`（CRuby・Spinel・意味論で一致）、`spinel_bug_reverse_each_next_live_array.rb`・
  `reverse_each_next_spec.rb`（CRuby と意味論が一致、Spinel は作ったときの配列を回す。`reports/2026-12-03-enumerator-next-live-array.md`）
