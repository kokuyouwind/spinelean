# 段階38: Symbol・定数・多重代入（2026-12-02）

docs/roadmap.md の L1 の最初として、Symbol・定数・多重代入を意味論と BalasRuby に足した（L1 の機能追加を始めることはユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。`DenoteProof.lean` の帰納法に
新しい式の場合を足しただけで通った。

## 何をしたか

- `Syntax.lean`: `Expr.sym s`・`Expr.const x`・`Expr.constSet x e`・`Expr.masgn ts rhs`、多重代入の左辺 `MTarget`（`var`・`cvar`・`ivar`）、
  `case/when` のパターン `CasePat.sym`
- `Eval.lean`: 値 `Value.sym`、ヒープの要素 `HeapObj.const x v`、`constGet`・`constO`・`constSetO`・`masgnVals`・`masgnO`
- `RubyM.lean`: `symLit`・`constM`・`constSetM`・`masgnM` と `denote` の場合。`DenoteProof.lean` に `eval_constSet`・`eval_masgn`・`denote_*`
- `SymConstLemmas.lean`: 仕様を証明するための補題（`symLit_run`・`constM_run`・`constSetM_run`・`masgnM_var2`・`masgnM_vars_arr` など）
- 目標プログラム `tests/programs/light_fib.rb`（`Specs/LightFib.lean`）: Symbol で状態を表す信号機 `next_light`・`cycle`、定数 `STEPS`、
  多重代入で回すフィボナッチ `fib_pair`。`cycle_call`（`n` 回進めた状態は `lightN n s`）・`fib_pair_call`（`fib_pair(n)` は `fibN n`）を証明した
- `harness/ast.rb`・`harness/locate.rb`・`SpinelRun.lean`・`Print.lean`: 読み書きと再パースの検査
- `harness/fuzz_gen.rb`・`harness/fuzz.rb`: `--l1` で Symbol・定数・多重代入を含むプログラムを作る
- テストプログラム: `symbol_basic.rb`・`symbol_hash.rb`・`symbol_nomethod.rb`（spinel-refuses）・`const_basic.rb`・`const_before_def.rb`・`masgn_basic.rb`
- `harness/balas_hints.rb`・`docs/balas-getting-started.md`・`tests/balas/`: 「まだない」の説明を、残った形（下の「入れなかったもの」）に入れ替えた

## 決めたこと

### Symbol

- 値は名前の String を持つ `Value.sym s`。`==` は名前の一致。`to_s`・`to_sym`・`inspect`・`length`・`size` と String の `to_sym`
- `inspect` と Hash のキーの表示は CRuby 4.0 に合わせる: `:name`、`{a: 1}`。名前が `=` で終わるキーは `{"c=": 1}`
- 書けるのは識別子（と末尾の `?`・`!`・`=` 1つ）の名前だけ。`:"a b"`・`:+`・`%s()`・式展開つきの Symbol は `harness/ast.rb` が読まない
- 大小の比較（`<` など）は意味論の対象外（CRuby は名前の比較だが、Spinel との一致を確かめていない）。ほかの二項演算子は NoMethodError。
  Spinel は `:a + :b` をコンパイルのときに拒むので、`symbol_nomethod.rb` は `spinel-refuses` の注釈つき

### 定数

- 状態 `St` に欄を足すと、`table_call_pure` などヒープとメソッド表の形を前提にした補題（35 ファイルほど）が崩れるので、
  定数はヒープの末尾に `HeapObj.const x v` として置く。読むときはヒープを探す（`constGet`）
- 書けるのはトップレベルの `X = e` だけ。メソッドの中から読める。代入する前に読むと NameError `uninitialized constant X`（CRuby・Spinel と一致）
- 2回目の代入は意味論の対象外（CRuby は警告を出して書き換える）。`X += 1` などの複合代入、`A::B`、クラス名を値として使う形は読まない

### 多重代入

- `a, b = e1, e2` は右辺を左から評価してから、左辺に左から代入する。右辺が1つで配列なら、その要素を配る。足りない左辺は nil、余った値は捨てる
- 左辺はローカル変数・インスタンス変数・クラス変数だけ
- 多重代入の値は、意味論では nil にしている（CRuby の値は右辺の配列）。そのため `harness/ast.rb` は、値を捨てる位置
  （最後でない文・トップレベルの文・`while` などの本体・値を捨てる位置の `if`・`case` の枝・`initialize` の本体・ブロックの値を使わない組み込み
  `each`・`times`・`each_pair`・`each_with_index`・`upto`・`downto`・`each_char`・`each_slice` のブロック）でだけ読み、ほかは読まない。
  この判定は信頼する基盤（`docs/trust-boundary.md`）

## 入れなかったもの

- `A::B` の形の定数、定数の再代入と複合代入、クラス名を値として使う形
- `*` を使う多重代入、左辺が変数でない多重代入（`xs[i]`・`obj.x`・入れ子の `(a, b)`）、多重代入の値を使う形
- 識別子でない Symbol、Symbol の大小の比較、`Symbol#to_proc`（`&:name`）

## 差分テスト

- CRuby 4.0.4・Spinel・意味論（両モード）で、上のテストプログラムと `light_fib.rb` がすべて一致した（Spinel のバグは見つからなかった）
- `harness/fuzz.rb --l1` のランダム差分テスト（seed 1・2）で、分類できない不一致はなかった
