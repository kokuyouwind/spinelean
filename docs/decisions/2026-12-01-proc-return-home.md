# 2026-12-01 作ったメソッドが動いている間の proc の return（BalasRuby 段階16）

段階15（PR #29）の「次の候補」は (a) 作ったメソッドが動いている間の `proc { return }`、(b) Spinel モードの 15 桁以上の `round(n)`、
(c) Struct・rescue・Hash（サブセットに入れる機能の追加なので承認が要る）だった。(a) を選んだ。

- 承認なしで進められるのは (a) と (b)。(b) は Spinel の誤差（printf・strtod・pow の組み合わせ）を写すか Spinel 側が直るのを待つもので、
  BalasRuby で書けるプログラムは増えない
- (a) は、段階14 で「対象外」として残した唯一の制御の流れ。proc を作ってガード節やコールバックとして使う書き方（`check = proc { |x| return -1 if x < 0 }`）は
  ふつうの Ruby でよく使い、これまでは意味論の対象外で止まっていた。段階14 で試してやめた設計（印をヒープに置くと全プログラムのヒープの形が変わる）を、
  **印が要るメソッドだけに置く** 形にすれば、段階15までのプログラムの意味も定理も変えずに足せる

## CRuby と Spinel の挙動（2026-12-01 に CRuby 4.0.4 と固定した Spinel で確かめた）

次はすべて CRuby と Spinel で出力・終了ステータス・例外クラスが一致した（`tests/programs/proc_return_home.rb`・`proc_return_escape.rb`・
`proc_return_escape2.rb`・`proc_return_toplevel.rb`・`proc_return_in_block_lit.rb`・`proc_return_guard.rb`）:

- proc の `return v` は、その proc を作ったメソッドがまだ動いていれば、そのメソッドから v で戻る。作ったメソッドの中で呼んでも、`each` のブロックの中で呼んでも、
  別のメソッドに渡してそこで呼んでも（間のメソッドは通り抜ける）同じ
- 再帰では、proc を作った回の呼び出しから戻る（深い回で外側の回の proc を呼ぶと、外側の回から戻る）
- `yield` で呼ばれるブロック・`&blk` に渡すブロックの中で作った proc の `return` は、ブロックを書いたメソッドから戻る
- 作ったメソッドが終わった後で呼ぶと LocalJumpError（`unexpected return`）。同じメソッドの別の（新しい）呼び出しの中で呼んでも LocalJumpError
- トップレベルで作った proc の `return` は、メソッドの中で呼んでもプログラムを終える（終了ステータス 0）

**差があったもの**（Spinel のバグの候補。`reports/2026-12-01-nested-proc-return.md` に下書き、未提出）:

- `proc { }`・`lambda { }` の本体の中で作った proc の `return`: CRuby は外側のメソッド（lambda の中なら lambda）から戻るが、Spinel はその proc から戻るだけ
  （`tests/programs/proc_return_nested.rb`、`# known-diff: spinel-nested-proc-return`）
- lambda の本体の中で `&blk` のメソッドに書いたブロックの `return` は、Spinel がコンパイルを断る（C のコンパイルエラー）

## 決めたこと

1. **呼び出しの印**: 本体に `return` を含む proc（lambda でない `procLit`。`&blk` に渡すブロックを含む）を書いたメソッド（`Expr.hasProcRet`。入れ子の Proc の本体の中も数える
   静的な判定）を呼ぶたびに、ヒープの末尾に `HeapObj.home` を置き、その番地への参照をローカル変数 `%home`（`homeKey`）に入れる（`withHomeO`）。
   番地は置くたびに新しいので、呼び出しごとに違う。`hasProcRet` でないメソッドの呼び出しは何もしない（段階15までと同じヒープと環境）。
   本体が `hasProcRet` な lambda の呼び出しも印を置く（lambda の中で作った proc の `return` は lambda から戻る）
2. **Proc は印を環境に写す**（`procEnv`。`self` と同じ扱い）。`yield` で呼ばれるブロックは呼び出し元の環境で動くので、ブロックの中で作った proc も、
   ブロックを書いたメソッドの印を持つ。proc の本体の中で作った proc は、外側の proc が持っている印（外側の proc を作ったメソッドのもの）を持つ
3. **proc の本体の `return v`**（`procRetErr`）: 環境に印 `k` があれば新しい失敗 `Error.retHome k v`、なければ（トップレベルで作った proc）段階14 の `retProc a v`。
   `retHome k v` は途中のメソッドの呼び出し・ブロック・while を通り抜け、印 `k` の呼び出し（`catchHomeO`）が値 v で戻る
4. **トップレベルまで来たもの**（`topError`）: `retHome` は作った呼び出しがもう終わっているので LocalJumpError（`unexpected return`）。`retProc` は正常終了
   （段階14・15 では対象外にしていた）。Ruby では `return` を実行したところで例外になるが、`rescue` を持たない意味論では、ここまで伝えても出力と例外クラスは同じ
5. **Spinel モードでは、本体が `hasProcRet` な Proc の呼び出しを意味論の対象外にする**（`nestedProcRetSpinel`）。上の差（proc・lambda の中で作った proc）を
   避けるため。`&blk` に渡すブロックの中で作った proc は Spinel も CRuby と同じだが、意味論では `&blk` のブロックも `proc { }` も同じ Proc なので、まとめて対象外にした
   （`proc_return_in_block_lit.rb` は `# lean-out-of-model: spinel`）
6. **`harness/ast.rb`**: `initialize` の中（lambda の本体を除く）に書いた proc の `return` を読まない（段階14 は `&blk` に渡すブロックだけだった）。
   CRuby では `new` の値に影響しないが、意味論では `initialize` の値になってしまうため。これは信頼する基盤の判定
7. **段階14 の `homeO` の `retProc` の枝は残す**。トップレベルに書いた `&blk` のブロックの `return`（印がない）は、これまでどおり `homeO` が `ret` に戻してプログラムを終える。
   メソッドの中に書いた `&blk` のブロックは印を持つので `retHome` になり、`homeO` を通らずにブロックを書いたメソッドが受け止める（戻り先は段階14と同じ）

### 試してやめた設計

- **呼び出しの深さとヒープの大きさの組を印にする**（ヒープに何も置かない）: 印を置かないと、proc を作った呼び出しと、その外側で同じヒープの大きさのときに
  始まった呼び出しを区別できない（作った呼び出しが終わった後、外側の呼び出しが誤って受け止める）。深さも状態にないので、`St` にフィールドを足すことになる
- **すべての呼び出しで印を置く**: 段階14 で見送ったのと同じで、段階15までのすべてのプログラムのヒープの形と定理が変わる

## 一般の定理と補題の主張の変更

- `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、`withHomeO` を通す枝まで証明を延ばした（`withHomeO_congr`・`withHomeO_eventually`・
  `conv_of_catchHomeO`・`conv_of_restoreMatch`）。`Correct.lean` の文面は変えていない
- DSL から生成したメソッドは印を置かない（`RecFn.codegen_noProcRet`・`GenFn.codegen_noProcRet`、`NoWhile.lean`）。`gen_codegen_correct` などの証明はこれで
  `withHomeO_false` に書き換える。`GenProof.lean`・`GenRangeError.lean` の式のレベルの補題（凍結していない）には、section の変数 `hmd : md.body.hasProcRet = false` を足した
- **凍結していない補題に前提を足した**: メソッドの呼び出しを本体の実行に書き換える補題（`table_call`・`table_call_pure`・`table_call_error`・`table_call_ret`・
  `table_block_call(_error)`・`table_proc_call(_brk)`・`table_lambda_call`・`table_procArg_call(_error)`・`table_call_pure'`・`table_call_ret_pure`・`newObj_of_body(')`）に、
  `hp : 本体.hasProcRet = false` を、具体的な本体なら自動で示す既定の引数（タクティク `no_proc_ret`）として足した。印を置くメソッドでは本体の実行の形が変わる
  （ヒープの末尾に印がつく）ので、前提がないと主張が偽になる。段階0〜15 の例の定理は呼び出し側を変えずにすべて通る（主張は変えていない）

## 目標プログラムと定理（`ProcReturnExamples.lean`、補題は `ProcReturnLemmas.lean`）

`tests/programs/proc_return_guard.rb`:

- `checked_sum_call`（**proc の `return` で作ったメソッドから戻る**）: `check = proc { |x| return -1 if x < 0 }` を a、b で呼び、どちらかが負なら -1、
  そうでなければ `a + b`。ヒープの末尾に印と `check` の Proc を置き、出力とローカル変数は変えない
- `first_square_at_least_spec`・`_found`・`_missing`（**別のメソッドに渡した proc の `return`**）: `found = proc { |x| return x if x * x >= t }` を
  while の中で `run_check(found, i)` に渡して呼ばせる。`found` の `return i` が `run_check` を通り抜けて、x² ≥ t になる最初の x を返す（なければ -1）。
  while の不変条件で示した（`whileM_of_inv'`）
- `proc_return_guard_rb_program`: ファイル全体の出力（両モード）。最後に `make_guard` が返した proc を呼ぶので LocalJumpError で止まる

## 差分テスト

- テストプログラム: 上の 6 本と `proc_return_nested.rb`（`# known-diff:`・`# lean-out-of-model: spinel`）
- ランダム差分テスト（`harness/fuzz_gen.rb`）: 段階15の後に、3割くらいのプログラムへ `def hN(f, x) v = f.call(x); (v + 1) end` と
  `def rN(p0) q = proc { |y| return (e) if c; e }; v0 = q.call(e); v1 = hN(q, e); e end`、`puts(rN(e))` を足す。決めるのは段階14・15と同じ別の乱数で、
  式の中から hN・rN は呼ばないので、足さないプログラムは段階15までと同じ
- 結果（2026-12-01、縮小なし）: シード 41 の 300 本は 199 一致・101 既知で、新しい種類の不一致なし（うち 100 本に proc の `return` がある）。
  `fuzz-smoke`（シード 1 の 60 本）は 43 / 4 / 13 → 42 一致 / 3 int64-overflow / 15 out-of-model（足したメソッドで while を含むプログラムが増え、Spinel モードのあふれが
  対象外に移った）
- シード 42（`--procs`）の 300 本は 215 一致・84 既知・1 件の `spinel-compile-error`（30 番。段階14 の yield ブロックの `return` を使うメソッドを、段階16 の proc の本体から呼ぶ形。
  Spinel が生成した C が `sp_box_int` の型で通らない）。CRuby と意味論の両モードは一致している。行を削る縮小で次まで小さくしたが、手で書き直した小さい形では再現しなかったので、
  原因の特定と報告の下書きは次に回す:

```ruby
def m0(p0, p1, p2)
end
def r1(p0)
  k = K.new
  v0 = k.y0(p0) { |y2| return (((y2 % -4777941) / (82256363050882 && p0))) if m0(y2, 27588, (4611686018427387904 - p0)); (3037000500 - -(4294967296)) }
end
def h2(f, x)
end
def r3(p0)
  q = proc { |y2| return ((r1(y2) % y2)) if true; (r1(-9223372036854775808) + r1(12)) }
  v1 = h2(q, (if (false != true) then 9 else (p0 * v0) end))
end
class K
  def y0(p0)
    v1 = (-5 * (-2 / 12))
    v2 = yield(p0)
    return (p0) if ((-2 <= v1) || true)
    (v1 / yield(4611686018427387904))
  end
end
k = K.new
x3 = k.y0(0) { |y1| (y1 - (case (-4 % 5) when 3, 2...2 then y1 else y1 end)) }
```

## 次の候補

- 上の `spinel-compile-error` の原因の特定（Spinel のバグなら `reports/` に下書き）
- Spinel モードの対象外を `&blk` に渡すブロックの中の proc では外す（Proc が `&blk` のブロックかどうかを意味論が覚える必要がある）
- Spinel モードの 15 桁以上の `round(n)`（段階15 から持ち越し）
- Struct・rescue・Hash（サブセットに入れる機能の追加なので承認が要る）
