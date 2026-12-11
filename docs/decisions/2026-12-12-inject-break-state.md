# 状態を変えるブロックの inject を break で抜ける形（2026-12-12）

## 背景

docs/decisions/2026-12-12-inject-break.md の `injectO_brk` は、ブロックが状態を変えない形だけを扱った。
ふつうの Ruby では、畳み込みのブロックの中で外の変数を数えたり、外の配列に積んだりしてから `break` で抜けることがある
（`xs.inject(0) { |a, x| n += 1; break a if x > u; a + x }`）。そのとき、`inject` のあとの状態（外の変数・ヒープ）が
どの要素まで調べたかで決まることを言えるようにする。

## 決めたこと

意味論は変えていない。補題と仕様を足した。

- `InjectBreakLemmas.injBrkCnt`: `injBrk` が調べる要素の数。`break` した要素まで数え、終わりまで回れば列の長さ
- `injectO_brkS`: 状態の約束 `I j`（`j` 個の要素を調べ終えた状態）を呼ぶ側が決める。ブロックが `I i` の状態から、値を返すか
  `break` で抜け、そのあと `I (i + 1)` を満たすなら、`inject` は `injBrkVal (injBrk g init ys)` を返し、そのあとの状態は
  `I (injBrkCnt g init ys)` を満たす。初期値のない `inject` は最初の要素をブロックに渡さないので、`I 0` から `I 1` に進める前提
  `hskip` を置いた。`next` も状態を受け取るので、`I i` のもとで `i` 番目を返すことを前提にした
- 既存の `injLoop_brk`・`injectO_brk` は `I := fun _ s => s = st` の系にして、証明の重複を消した（主張は変えていない）
- ブロックの値 `g` は状態によらない形のままにした。外の状態を読む値（`out.size` を返すなど）は、まだ扱わない

仕様は tests/programs/inject_break_state.rb（`Specs/InjectBreakState`）に書いた。

| 仕様 | Ruby | 値と状態 |
| --- | --- | --- |
| `seen_until_call` | `n = 0; xs.inject(0) { \|a, x\| n += 1; break a if x > u; a + x }; n` | 調べた要素の数 `stopCnt (· ≤ u) xs`。状態は変えない |
| `push_until_call` | `out = []; (1..k).inject(0) { \|a, x\| out << x; break a if a + x > u; a + x }; out` | 新しい配列（ヒープの末尾）に `[1, …]` の先頭 `capCnt u 0 [1, …, k]` 個 |
| `compared_until_neg_call` | `n = 0; xs.reduce { \|a, x\| n += 1; break a if x < 0; a > x ? a : x }; n` | ブロックに渡した要素の数 `cmpCnt xs`（先頭は渡さない）。状態は変えない |

`seen_until`・`compared_until_neg` の約束は「環境の `n` が調べた数」で、`compared_until_neg` は初期値がないので `n = j - 1`
（自然数の引き算で `j = 0` のときも 0）にした。`push_until` の約束は「ヒープの末尾の配列が `[1, …, j]`」。
CRuby・Spinel・意味論の出力は一致した。
