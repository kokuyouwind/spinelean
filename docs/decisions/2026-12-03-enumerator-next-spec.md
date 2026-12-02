# 段階52: Enumerator#next と loop の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階51 の「次の候補」の先頭にあった
`next` の一般の仕様と `loop` の一般の仕様を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない（証明を足しただけ）。

## 証明したもの（`lean/SpinelSem/EnumNextLemmas.lean`）

組み込みの配列の `each` の Enumerator について、Enumerator の状態を `ArrEnumAt h a b i`（番地 `a` の Enumerator が番地 `b` の配列の
`each` を覚え、次に返す位置が `i`。`peek` で覚えた値も終わった印もない）で表した。

- `arr_each_enumr`: ブロックなしの `xs.each` は、ヒープの末尾に `ArrEnumAt _ n b 0` の Enumerator を作る
- `arr_enum_next`: `i < ys.length` なら `next` は `ys[i]` を返し、`ArrEnumAt _ a b (i + 1)` にする。ローカル変数・出力・積んだ変数は
  変えず、ヒープは番地 `a` だけを書き換える
- `arr_enum_next_end`: `ys.length ≤ i` なら `next` は StopIteration（"iteration reached an end"）
- `loop_stops`: 値を使わない位置の `loop do ... end` は、本体が回るたびに不変条件 `I n` を `I (n + 1)` に進めるか、StopIteration で
  止まって `Q` を満たすなら、nil を返して `Q` の状態で止まる
- 例: `tests/programs/enum_ext_sum.rb` の `ext_sum`（`xs.each` の Enumerator を `loop` の中で `next` して足す）は、どんな整数の配列でも
  `xs.sum` を返す（`Specs/EnumExtSum.lean` の `ext_sum_call`）

## 決めたこと

- **2段の呼び出しを補題に分ける**: `next` は `self.%next_ok` と `self.%each_pack { ... }` を呼び、`%each_pack` は覚えた配列の `each` に
  ブロックを渡す。`arr_enum_pack_stops` で「`%each_pack` は配列の `each` と同じに要素を渡す」を段階45 の `EachStops` と同じ形
  （ブロックが不変条件を進めるか `break` で抜ける）で示し、`next` の回し直し（`arr_enum_scan`・`arr_enum_scan_end`）はそれを使う。
  `break` 以外の失敗（例外）でブロックを抜ける形は `%each_pack` の補題に入れていない（`next` の中のブロックは例外を出さない）
- **`EnumrFree ms`**: ファイルで `class Enumerator` を開いて `next` などを定義すると、組み込みの本体より先に見つかる。それがないことを
  前提にした（内部で呼ぶ名前の一覧 `enumrNextNames` について、メソッド表に見つからないこと）。具体的なプログラムなら `rfl` で示せる
- **位置の Integer の範囲**: Spinel モードでは位置 `@%pos` と回し直しの添字 `%i` が Integer に収まる必要があるので、
  `c.mode = .cruby ∨ ys.length < 2^63 - 1` を前提にした（段階4 のスタックの `push` と同じ形）
- 作ったばかりの Enumerator は `@%pos` が nil（`orOp` で 0 と読む）なので、`ArrEnumAt` は「`@%pos` が `i`、または `i = 0` で nil」とした

## まだないもの（次の候補）

`peek`・`rewind` の一般の仕様、Range・Integer・String の Enumerator、`with_index` などで重ねた Enumerator、値を使う位置の
`loop`（`%loop_v`）、`next` のあいだに配列を書き換える形の仕様の例。段階51 の残り（ブロックを覚える Enumerator の `chunk { }.each`、
組み込みの Array の `find`・`any?` の一般の仕様、Float の比較の推移律、StopIteration#result）も続く。
