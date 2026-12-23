# 任意の ARGV を扱う設計（2026-12-23）

> 実装した記録: 2026-12-23-argv-args.md・2026-12-23-argv-theorems.md・2026-12-23-argv-frozen.md（`ARGV`）、2026-12-23-stdin-env.md（標準入力と `ENV`。標準入力は
> StringIO ではなく行の配列にした）。

ユーザーの「空の ARGV を一旦の前提としつつ、任意の ARGV が扱えるようにする設計も立てておいて」（2026-12-23）を受けた設計。
この記録は設計だけで、意味論・harness・定理は何も変えていない。基準は CRuby 4.0.4 と Spinel 3e1072e301。

## 結論

**引数の列を、プログラムの最初の文の前に置く定数 `ARGV` の代入として渡す。** プログラムの AST は、引数の列 `args` を受け取る Lean の
関数 `programWith args` になる。全体の出力の定理は「どんな `args` でも」の形で書ける。

```lean
def programWith (args : List String) : Program := [
  .defn «total»,
  .expr (.constSet "ARGV" (.arr (args.map .str))),   -- 引数の列を置く文
  .expr (.puts [.call "total" [.const "ARGV"]]),
  .expr (.puts [.send (.const "ARGV") "size" []])]

/-- 引数なしで起動した場合。 -/
def program : Program := programWith []
```

- `Eval.lean`（意味論）と `runProgram` は変えない。既存の定理の主張も証明も変わらない
- 空の ARGV の対応は `args = []` の場合になる。空の前提で証明した定理は、そのまま残る
- `ENV` と標準入力は同じ形で足せる。`Time.now` は値の列を渡す形で足せるが、先に Time の値が意味論に要る。
  `File` は読むだけなら同じ形で足せて、書き込みには別の設計が要る（後述）

## 試作で確かめたこと

次のプログラムで、任意の `args` についての全体の出力を証明できた（`sorry` なし、公理は `propext`・`Classical.choice`・`Quot.sound` だけ。
ファイル1つの検査は約 3 秒）。

```ruby
def total(xs)
  xs.sum { |x| x.to_i }
end
puts total(ARGV)
puts ARGV.size
```

```lean
theorem program_output (m : IntMode) (args : List String) (h : InRange m args) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (programWith args) =
      { stdout := s!"{(args.map toI).sum}\n{args.length}\n", error := none }
```

- `InRange m args` は、Spinel モードで各引数の値と途中の和が int64 に収まるという前提。`"99999999999999999999".to_i` は CRuby では
  多倍長、Spinel では RangeError なので外せない。`0d` で始まる引数は、いまの意味論が Spinel モードで対象外にしているので、これも外れる
- `args = []` の版は、この定理から1行で出る
- 引数を置く文を1つ進める補題（`argv_step`）と、`args.map .str` が `rescue`・`while` を含まないという補題は、どのプログラムでも使い回せる
- 仕様の中心は、文字列の配列なら何でもよい `total` の仕様（`total_call`）で、ARGV とは関係なく書ける
- 引数 `3 -x`、`-5 1_000 0x1f z9`、引数なしの3通りで、CRuby・Spinel・意味論の出力が一致した

試したのは単純なプログラム1つで、引数で処理が分かれるプログラムや、ARGV を書き換えるプログラムの証明は試していない。

## 実測した挙動

表に違いを書いた行のほかは、CRuby と Spinel で同じだった。

| 書き方 | 結果 | この設計での扱い |
| --- | --- | --- |
| `ARGV.frozen?` | false。`<<`・`shift`・`clear` で書き換わる | 配列をヒープに1つだけ作るので合う |
| `ARGV[0].frozen?`・`ARGV[0] << "z"` | true・FrozenError | 要素は書き換えのない文字列 `.str`。書き換えと `frozen?` は意味論の対象外（違う答えは返さない） |
| `$*` | ARGV と同じオブジェクト | 同じ定数に読む |
| メソッド・クラスの中の `ARGV`、`Object::ARGV` | 同じ配列 | 同じ定数に読む |
| `ARGV = ["x"]` | CRuby は警告を出して置き換え、Spinel は黙って置き換える | 読まない（いまと同じ） |
| 引数が `--`・`--help`・空文字列・日本語 | そのまま入る | 同じ |
| 壊れた UTF-8 の引数 | そのまま入り、`valid_encoding?` が false | `List String` に入らないので定理の範囲外 |
| `LC_ALL=C` で起動 | CRuby では引数の encoding が UTF-8 でなくなる。Spinel は UTF-8 のまま | UTF-8 のロケールを前提にする |
| `gets`（引数あり） | 標準入力ではなく、引数の名前のファイルを読む | 後述の標準入力の節 |

## 比べた案

| 案 | 任意の ARGV の定理 | 変えるもの |
| --- | --- | --- |
| **A. 先頭に代入を置く（採用）** | 書ける | `harness/ast.rb`・`lean-src`・`bin/spinelean`・補題を1ファイル |
| B. 評価器の状態 `St` に入力を足す | 書ける | `Eval.lean` と、`St` を扱う補題。全体のビルドは約 2 時間。配列をヒープに置く処理は結局要る |
| C. メソッドの仕様だけを任意の配列で書く | 全体の出力は引数なしの場合だけ | なし（いまでもできる） |

- B を採らない理由: A で同じ定理が書けるので、意味論を変える利益がない。`$!` を状態に足さず、隠れた定数に読んだときと同じ判断
  （docs/decisions/2026-12-22-exception-cause.md）
- C は A と両立する。`puts total(ARGV)` のように ARGV をメソッドに渡す書き方なら、メソッドの仕様は A の証明にそのまま使える。
  A が入る前でもこの書き方を勧める

## 仕組み

### 置く場所

グローバル変数の初期化（`harness/ast.rb` の `gvar_init`）と同じく、最初のトップレベルの式の前に置く。ARGV を使うプログラムにだけ置く。
使わないプログラムは AST が変わらないので、既存の生成物も定理も動かない。

### 生成物

ARGV を使うファイルだけ、`spinel-sem lean-src` が `programWith` と `program := programWith []` を出す。`ARGV` への代入はユーザーの
プログラムからは読まないので、AST に `constSet "ARGV"` があれば引数を置く文だと分かる。JSON に印を足さなくてよい。

`bin/spinelean add` が作るものは次の2つ。

- `program_output`: 引数なしの場合の全体の出力。いままでどおり計算で証明する
- `ProgramOutputArgs`: 任意の引数の場合の主張のひな形。引数の列から出力を決める関数と前提は計算では作れないので、手で書く

任意の引数の定理は任意にする。`harness/targets.txt` の3列目に書いたファイルだけ、定理があることを検査する。

### 主張の書き方

- 出力は `args` の関数として、Ruby のコードを見なくても読める形で書く
- 前提（`InRange` など）は名前をつけて定義し、`args = []` と、差分テストで使う引数が前提を満たすことも示す。
  満たす引数がない前提で、意味のない定理になるのを防ぐため

### 差分テスト

テストプログラムの先頭に `# argv: 3 -x あ` の行を書けるようにする。行ごとに1回ずつ、CRuby・Spinel・意味論を同じ引数で動かして比べる。
意味論に渡す引数は、`harness/ast.rb` が代入の右辺に入れる。

- `harness/runners.rb` は引数があるとき `LC_ALL=C.UTF-8` で動かす。いまの環境は `LANG` が空なので、指定しないと CRuby の結果が変わる
- Spinel のコンパイル結果は引数によらないので、キャッシュはそのまま使える
- ランダムな引数（空文字列、空白・改行入り、`-` で始まるもの、日本語、数字に見えるもの）で比べる `harness/argv_check.rb` を足す
- Spinel のテストには、引数を書いたファイル（`*.rb.args`）つきのものが 17 本ある。いまは引数なしで動かして合わなければ「仕様差」に
  数えているが、引数を渡せばふつうに一致・不一致を数えられる

### 信頼する基盤

`docs/trust-boundary.md` の「引数なしで起動した」という前提は、次の2つに変わる。

- OS から渡った引数の列が、CRuby と Spinel の `ARGV` に順番どおり入ること（差分テストで確かめる）
- UTF-8 のロケールで起動し、引数がどれも正しい UTF-8 であること。NUL 文字を含む引数は OS が渡せないが、定理がその分広いだけで害はない

## 空の ARGV からの移行

空の ARGV の対応（2026-12-23-argv-empty.md。PR #480）は、この設計に合わせて、定数 `ARGV` を最初の文の前に空の配列で
1回だけ作る形になった。移行は、その代入の右辺を引数の列に差し替えるだけになる。トップレベルに `def` と `class` しかない
プログラムには代入が入らないが、ARGV を読む文が動かないので、引数によらない。

1. **差分テストに引数を通す**: `# argv:` の行、`runners.rb`・`compare.rb`・`ast.rb`、`argv_check.rb`。定理は動かない
2. **定理を任意の引数にする**: `lean-src` の `programWith`、共通の補題のファイル `ArgvLemmas.lean`、`bin/spinelean add` のひな形、
   仕様の手引き。実証として、上の `total` と、引数で処理が分かれるプログラムを1つずつ証明する
3. **要素の凍結**: `freeze` の対応（docs/decisions/2026-12-22-freeze.md、別の PR）が入ったあと、`frozen?` か FrozenError を使うプログラムでだけ、
   要素を凍結した文字列にする

1 と 2 はどちらも `Eval.lean` を変えないので、意味論を変える PR の順番待ちに入らない。空の前提で書いた `X.program` の定理は、
`program := programWith []` になっても主張の文面は同じで、弱くならない。

## ほかの外の入力に広げる

同じ「先頭で値を置く」形で、どこまで足せるかの見通し。本数は Spinel の `test/` の 21,271 ファイルを文字列で数えたもので、読めるようになる本数ではない。

| 入力 | 本数 | 渡し方 | 要るもの |
| --- | ---: | --- | --- |
| `ARGV` | 2,406 | 文字列の配列 | この設計 |
| 標準入力（`$stdin`・`STDIN`） | 36 | 入力全体を持つ StringIO | StringIO にない動きを読まない判定。`gets` は ARGV が空のときだけ標準入力になるので、そこで場合を分ける |
| `ENV` | 313 | 名前と値の Hash | ENV は Hash ではない（`ENV.class` は Object）ので、読むメソッドを `[]`・`fetch`・`key?` などに絞る。全体を並べるメソッドは実行環境で結果が変わるので読まない |
| `Time.now`・`Process.clock_gettime` | 83 | 時刻の列。呼ぶたびに先頭から取る | Time の値を意味論に入れること。差分テストで時刻をそろえる方法 |
| `File` | 503 | パスから中身への Hash | 読むだけなら同じ形。書いた後のファイルの中身を定理で言うには、実行結果 `RunResult` にファイルを足す必要があり、意味論の変更になる |

入力が2つ以上になったら、引数を1つずつ増やさず、`structure Input where args : List String := []; stdin : String := ""; ...` に
まとめて `programWith (i : Input)` にする。ARGV だけの間は `List String` のままにする。

勧める順番は、ARGV、標準入力、ENV。`Time.now` と `File` は、それぞれ別の設計の記録を書いてから始める。
