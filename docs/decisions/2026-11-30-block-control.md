# 2026-11-30 block_given?・next・break と、トップレベルのメソッドへのブロックを足す（BalasRuby 段階7）

段階5（docs/decisions/2026-11-30-yield.md）で「入れなかったもの」にした、ブロックまわりの制御を足す。黒曜さんの「マージしたので次をよろしく」
（2026-11-30）で、サブセットに足すことも含めて承認済み。目標は、`break` で早期終了する探索と、`block_given?` で分岐するメソッドの仕様の証明
（`tests/programs/search_break.rb`）。

`&blk`・`blk.call`・`proc`・`lambda` は **この段階では入れない**（下の「入れなかったもの」）。計画（plans/microspinel-plan.html）では
proc / lambda は「後で判断する候補」で、ブロックの拡張そのものの段階は計画にない。

## Spinel の挙動（2026-11-30 に CRuby 4.0.4 と固定した Spinel で確かめた。推測ではない）

次はすべて CRuby と Spinel で出力・終了ステータス・例外クラスが一致した（テストプログラムに残した）:

- `each`・`map`・`times`・while の中の `next` / `next v` / `break` / `break v`（`map` の `next v` はその要素の値、`break v` は `map` の値）
- `yield` で呼ばれたブロックの `break v`: ブロックを渡した呼び出しが値 v で終わる。入れ子のブロックから `break` すると、
  その `break` を **書いた** ブロックを渡した呼び出しだけが終わる（`block_nested_break.rb`）
- `block_given?`（ブロックの中では、ブロックを書いたメソッドについての値。トップレベルでは false）
- トップレベルの `def` へのブロックつきの呼び出しと `yield`。**ブロックを使って自分を再帰で呼ぶトップレベルのメソッドは Spinel もコンパイルする**
  （段階5で見つけたコンパイル拒否は、クラスのインスタンスメソッドだけ。`block_nested_break.rb` に入れた）
- ブロックなしの `yield` は LocalJumpError（トップレベルのメソッドでも同じ）
- `proc { }` / `blk.call` は Spinel も動き、変数を参照でとらえる（今回は読まないので、テストプログラムには入れていない）

## 決めたこと

1. **構文**: `Expr.blockGiven`、`Expr.next : Expr → Expr`、`Expr.brk : Expr → Expr`（値なしは nil のリテラル）、
   `Expr.callBlock f args ps ls body`（トップレベルのメソッド f へのブロックつきの呼び出し）。
   `harness/ast.rb` は `next` / `break` を、ブロックか while の中でだけ読む（メソッドの本体の直下や while の条件なら `Unsupported`）。
   値は0個か1個（`next a, b` は `Unsupported`）。`proc`・`lambda`・`iterator?` は今までどおり `Unsupported`
2. **制御の流れは `Error` の構成子で表す**: `next v`・`brk v` は「生の」合図、`brkOut d v` は `yield` で呼ばれたブロックから外に出る `break`
   （`d` は下の 5.）。例外（`exc`）と同じく、`bindO` はそのまま通す
3. **受け止める場所**（`handleO`）:
   - ブロックの本体（`blockO`・`yieldBlkO`）: `next v` は本体を値 v で終える（正常に終わったのと同じ）
   - 組み込みの `each`・`map`・`times`（`catchBrkO`）: `brk v` で繰り返しをやめ、呼び出しの値を v にする
   - while: 本体の `next` は次の繰り返しへ、`brk v` はループを値 v で終える
4. **`block_given?`**: ローカル変数に段階5の印（`blockMarker`）があるか。ブロックの本体は呼び出し元のローカル変数の上で動くので、
   ブロックの中で書いた `block_given?` はブロックを書いたメソッドについての値になる（CRuby と同じ）
5. **`yield` で呼ばれたブロックの `break` の行き先**: ブロックを渡した呼び出し（`callBlockO`）は、呼び出し元の変数を `frames` に積んでから
   メソッドを呼ぶ。`yieldBlkO` は本体の `brk v` を、`frames` の先頭（ブロックを書いたメソッドの変数）を取り出した **後の** `frames` の長さ `d` をつけた
   `brkOut d v` にして返す（ブロックの中だけの変数を戻し、書き換えた変数を `frames` に書き戻すのは正常に終わったときと同じ）。
   `callBlockO` は `brkOut d v` の `d` が自分が積む **前の** `frames` の長さと等しいときだけ受け止め、値 v で戻る。ほかの `d` はそのまま外に出す。
   ブロックを書いたメソッドを呼んでいる `callBlockO` だけがこの長さを持つ（間にある呼び出しは、もっと深いところで積んでいる）
6. **トップレベルのメソッドへのブロック**: `callBlock` は、クラスのメソッドへの呼び出し（段階5の `blockDispatchO`）と同じく、
   メソッド名 `blockName f` を呼び出し先に渡す（印を入れて f を呼ぶ）。`callBlockO` で包むのも同じ
7. **外に漏れた合図**: メソッドの本体の外に出た `next` / `brk` / `brkOut` は、BalasRuby ではおきない（`harness/ast.rb` がブロックと while の外を読まない）。
   `spinel-sem` は `LeanOutOfModel` として報告する。Ruby の `break from proc-closure`（LocalJumpError）はこの段階では作れない（Proc を読まないため）
8. **`hasWhile`**: `callBlock` を含む式は `true`（段階5の `sendBlock` と同じ。Spinel の昇格の後処理を while と同じように適用する）
9. **翻訳**（`RubyM.lean`）: `blockGivenM`、`nextM v`、`breakM v`（`RubyM.throw`）、`callBlockM call f vs blk`。
   `whileLoop` も `handleO` で `next` / `break` を受け止める。読める Lean のコードは
   `callBlockM call "each_below" [← var "n"] (blockM ["i"] ["i"] (do ... breakM .nil ...))` のようになる

### 試してやめた設計

- `break` を「ブロックを渡した呼び出しの識別子」（呼び出しごとの番号）でつける: 状態に番号の発行元を足すことになり、`St` の既存の補題をすべて直す必要があった。
  `frames` の長さはすでにある情報で、入れ子の `break` の差分テストとも一致したので、こちらにした

## 凍結済みの主張への影響

`Correct.lean` は一行も変えていない（`git diff origin/main -- lean/SpinelSem/Correct.lean` が空）。`Expr` と `Error` に構成子が増えたので、
`DenoteCorrect` / `RunDenoteCorrect` などの全称の主張は、より多くのプログラムについて述べるようになった（強めの方向）。
既存の構成子のうち、ブロックの本体・組み込みのブロック・while・`yieldBlkO`・`callBlockO` の **意味** は、`next` / `brk` / `brkOut` が来たときだけ変わる。
段階6までのプログラムはこれらを作れないので、振る舞いは変わらない。証明（`DenoteProof.lean`）は `handleO` / `catchBrkO` / `callBlockO` の合同の補題で広げた。

凍結していない補題の主張は次のように変えた（呼び出し側はすべて直した）:

- `yieldBlkO_cons`（`YieldLemmas.lean`）: 右辺を `handleO` の形に書き直した（`break` の場合が増えたため。正常に終わる場合の結論は同じ）

段階0〜6の例の定理の主張は変えていない。

## 証明した仕様（`BlockCtlExamples.lean`、補題は `BlockCtlLemmas.lean`）

- `each_below_run`（高階の仕様）: ブロック `y` が `i < j` 回目では成功して不変条件を進め、`j < n` なら `j` 回目で（`next`・`break` 以外の）失敗、
  たとえば `brkOut` で止まるとする。このとき `j = n` なら `each_below(n)` は n を返し、`j < n` ならブロックと同じ失敗で止まる
- `index_of_found` / `index_of_missing`（**`break` で早期終了する探索**）: `t` が `xs` の `j` 番目に初めて現れるなら `index_of(xs, t)` は `j` を、
  現れなければ nil を返し、状態を変えない。`break` で `each_below` の残りを実行しないことを、`each_below_run` の失敗の場合として使う
- `sum_below_block` / `sum_below_plain`（**`block_given?` で分岐するメソッド**）: ブロックが関数 `g` のようにふるまうなら `g 0 + ... + g (n - 1)`、
  ブロックなしなら `0 + 1 + ... + (n - 1)`（`psum_id_two` で `n (n - 1) / 2`）。途中の和が Integer の範囲に収まること
- `odd_sum_spec`（**`next`**）: `next if i % 2 == 0` で偶数を飛ばし、奇数の和を返す
- `search_break_rb_program`: search_break.rb 全体の出力（両モード）

## テストプログラム

- `search_break.rb`（目標）、`block_control.rb`（クラスの `each` と組み込みのブロック・while の `next` / `break`、`block_given?`）、
  `block_nested_break.rb`（入れ子の `break` の行き先、トップレベルの再帰する yield メソッド、最後に LocalJumpError）、`block_given_top.rb`
- いずれも CRuby・Spinel・意味論（両モード）で一致

## ランダム差分テスト

`harness/fuzz_gen.rb` は、`yield` を使うクラス `K` のメソッドの半分ほどで `yield` を `if block_given?` で守り、ブロックを渡す文の2割ほどを
ブロックなしの呼び出しにする（ブロックなしなら else の式）。ブロックの本体（組み込み・`K` のメソッドとも）の3分の1ほどに
`next if 条件` / `break if 条件`（`K` のメソッドへのブロックでは値つきも）を入れる。
2026-11-30 にシード 7 で 400 件を流し、未分類の不一致は 1 件（298 一致、既知 101: int64 のあふれ 52・対象外 45・既知のバグ 4）。
その1件は段階7と関係のない Spinel のバグの候補だった: **`n.times { n = ... }` でブロックの中で受け手の変数を書き換えると、Spinel だけ回数が変わる**
（`reports/2026-11-30-times-receiver-reevaluated.md`、`tests/programs/spinel_bug_times_receiver.rb`）。

## 入れなかったもの（次の候補）

- **`&blk`・`blk.call`・`proc` / `lambda`**: Proc は値として外に出られ（変数に入れる・返す・あとで呼ぶ）、とらえた変数を **参照で** 共有する
  （Spinel も同じことを確認）。今の「ブロックの本体は呼び出し元の変数の上で動き、変数は `frames` に積む」設計は、ブロックが呼び出しの間しか
  生きないことに頼っている。Proc を入れるには、とらえた変数をヒープの箱に置く（変数を共有する環境）か、呼び出しの外に出ない Proc だけに絞って
  `&blk` の受け渡しを `frames` の上でやり直すかを決める必要がある。範囲が大きいので段階を分ける
- 組み込みの `each` などに引数2つ以上のブロック（配列の配列が要る）
- `redo`・`retry`・`return`（ブロックの中の `return` はメソッドから戻る。BalasRuby ではまだ `return` 自体を読まない）
