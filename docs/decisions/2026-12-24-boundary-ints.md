# 64ビットの境界の Integer を、添字・個数・長さ・幅として渡したとき（2026-12-24）

## 目的

`[1, 2, 3][2**70]` は、CRuby でも Spinel でも RangeError になる。意味論は nil を返していた。
境界の値でどうなるかは、証明で確かめたいところそのものなので、ユーザーの判断で、記録だけにせず意味論を直した。
今後も、境界の値で見つけた食い違いは意味論に入れて直す。

## 決めたこと

### `long` に収まらない Integer は RangeError

CRuby は、添字・個数・長さの引数を C の `long` に変換する（`NUM2LONG`）。Spinel も同じ範囲で調べる。
意味論も、`long` に収まらない Integer を渡されたら `bignum too big to convert into 'long'` の RangeError にする。

| 引数 | 主なメソッド | 境界での挙動 |
| --- | --- | --- |
| 添字 | `[]`・`at`・`slice`・`dig`・`fetch`・`values_at`・`delete_at`・`insert`・`byteslice`・`getbyte`・MatchData と Struct の `[]` | `2**63 - 1` は nil か IndexError、`2**63` は RangeError |
| 個数 | `first`・`take`・`drop`・`last`・`min(n)`・`max(n)`・`rotate`・`combination`・`cycle`・`each_slice`・`*` | 入れ物を先に作るものは、`2**60` 以上で ArgumentError（`array size too big` など） |
| C の `int` | 組の番号・`split` の上限・基数・丸める桁数 | `2**31` から RangeError（`integer … too big to convert to 'int'`） |
| 終わりが `2**63 - 1` の Range | `slice`・`slice!`・`values_at`・`fill` | CRuby は終わりに 1 を足してあふれる。`xs[0..2**63-1]` は空の配列、`xs.slice!(1..2**63-1)` は ArgumentError |
| 終わりが `2**63 - 1` の Range への代入 | `String#[]=` | CRuby は同じようにあふれ、`s[0..2**63-1] = "x"` が先頭への挿入になる。Spinel は末尾まで置き換える（Spinel モードもそうする） |
| 幅 | `ljust`・`rjust`・`center` | `2**63 - 1` は ArgumentError（`argument too big`） |

Spinel の結果が CRuby と違うところ（大きな個数でも値を返す `min(n)` など）は、Spinel モードでは意味論の対象外にした。

### NoMemoryError になりうる大きさは対象外

`"x".ljust(2**62)`・`1 << 2**62`・`{1 => 2}.first(2**40)` は、CRuby では NoMemoryError になる。
ただし、NoMemoryError になるかどうかは、環境のメモリの大きさで変わる。意味論はメモリの大きさを持たないので、例外にも値にもせず、
対象外で止める。前は、意味論のプロセスが落ちることがあった。

| 式 | 意味論 |
| --- | --- |
| `1 << k`（`k ≤ 2**30`） | 値 |
| `1 << k`（`2**30 < k < 2**66`） | 対象外 |
| `1 << k`（`2**66 ≤ k`） | RangeError（`shift width too big`）。CRuby は、メモリの大きさによらずこの例外にする |

ほかのメソッドも、結果か、先に作る入れ物が 2^30 個を超えるところを対象外の始まりにした。

### 補題の形

- 配列と String の添字の補題（`arr_index_run`・`evalSend_index`）は、前提を足さず、結論を `arrIndexE`・`strIndexE` にした。
  `long` に収まらない添字も含めて、どんな Integer でも成り立つ
- 境界の値で何になるかは、`arrIndexE_cases`・`strIndexE_cases`（`lean/SpinelSem/BoundaryLemmas.lean`）が全部の Integer について決める
- 配列の中を指す添字（`i < xs.length`）には、`long` に収まるという前提が要らない
- 個数や幅の補題には「`long` に収まる」などの前提が要る。数が決まっていれば `omega` が自動で示す

主張を変えた補題の一覧は [docs/trust-boundary/changes/2026-12-24-boundary-ints.md](../trust-boundary/changes/2026-12-24-boundary-ints.md) にある。

## 確かめ方

- `make boundary-int-check`: `harness/boundary_int_cases.txt` の式を1つずつ CRuby・Spinel・意味論で動かす。受け手・メソッド・境界の値を
  ランダムに組み合わせた式も、CRuby と意味論で比べる
- 直す前に、組み込みのメソッドに境界の値を渡す式を約 14,000 件作って CRuby と比べた。配列・String・MatchData・Range は、
  対象外と読めないものを除いて全部一致した
- `tests/programs/int64_index.rb`・`int64_boundary_errors.rb`

## 残した食い違い

- `(1..).last(2**63, 1)` のように、引数の数も間違っている呼び出しは、CRuby と違う例外になることがある。境界の値とは関係がない
- `"abc".match?("b", 1)` のように、もともと意味論にない引数の形は、対象外のまま
