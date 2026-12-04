# 証明の重複を減らし、警告を切る設定を外す（2026-12-04）

段階79 のあとの検証（docs/decisions/2026-12-04-yield-protocol.md）で見つけて直していなかった問題のうち、証明の重複と
警告の設定を直した。機能は足していない。意味論（`Eval.lean`）の定義と凍結した主張には触れていない。
`lean/Checks.lean` をやめた件は docs/decisions/2026-12-04-remove-checks-lean.md に分けて書いた。

## 1. Enumerator の一般の仕様: 正常に終わる形と例外で止まる形を 1 本の証明にする

`map`・`to_a`・`select`・`reject`・`filter_map`・`partition`・`each_with_index`・`drop_while`・`take_while` の一般の仕様は、
`%each_pack` が正常に終わる形（`*_yieldsW`）と例外で止まる形（`*_errW`）で証明の約 9 割が同じだった。メソッドごとに
定理 `enumr_X_endW` を 1 本にまとめた。

- `%each_pack` の呼び出しを変数 `pack` に置き、前提 `hpk : pack = fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") ...` で結びつける
- 結論は組にする: `(ChunkYieldsW … pack … → 正常に終わる形の結論) ∧ (∀ cl m rv, ChunkErrW … pack … (.exc cl m rv) → 例外で止まる形の結論)`
- 証明は、メソッドを開いてブロックを組み立てるところまでを共有し、`%each_pack` の前提を当てたあとの数行だけを 2 つに分ける
- もとの定理は主張を変えずに残し、証明を `(enumr_X_endW … rfl …).1 hpack`・`(… ).2 cl m rv hpack` にした

`take_while` は、break で止まりうる形（`PackStopsW` を前提にする `enumr_take_while_stopsW`）と、break と例外の両方で
止まりうる形（`ChunkErrStopsW` を前提にする `enumr_take_while_errStopsW`）を `enumr_take_while_endW` にまとめた。
`enumr_take_while_errW`（ブロックが偽を返さずに例外まで進む形）は前提の形が違うので、そのまま残した。

足した定理: `enumr_map_endW`・`enumr_to_a_endW`・`enumr_select_endW`・`enumr_reject_endW`・`enumr_filter_map_endW`・
`enumr_partition_endW`・`enumr_each_with_index_endW`・`enumr_drop_while_endW`・`enumr_take_while_endW`。約 430 行減った。

## 2. `chunk_p_step` と受け渡しの段 `*_fwd`

- `YieldProtocol.lean` に、受け渡しのブロック 1 回ぶんの補題 `fwdBlk_ok`（外のブロックが値を返す）と `fwdBlk_brk`（break で
  止まる）を足し、`chunkYieldsW_fwd`・`chunkStopsW_fwd`・`chunkErrW_fwd`・`chunkErrStopsW_fwd` の 4 本で使った
- `ChunkPLemmas.lean` に、不変条件の変数の表の部分を組み立て直す `ChunkPInv.of_env` と、閉じた区切りを外のブロックに渡す
  `chunkP_flush`（結論の述語を引数にとる）を足した。`chunk_p_step` は約 370 行から約 290 行になった

## 3. 警告を切る設定を外す

`set_option linter.unusedSimpArgs false`（201 ファイル）と `linter.unusedVariables false`（87 ファイル）を外し、警告の元を直した。

- 手で書いたファイル: 使っていない simp の引数 1,355 個を消した
- 生成物（`FromRuby/*.lean`。`spinel-sem lean-src` が作る）: 翻訳したコードを開く等式 `Code.«m_eq»` の証明を
  `simp only [..., denote_unfold] <;> rfl` に変えた。`denote_unfold` は `SimpAttr.lean` に宣言した simp の集合で、
  `denote`・`denoteArgs`・`denoteList` と `bind` の整理の規則が入っている（集合を経由した規則には、使っていない引数の警告が出ない）
- 翻訳したコードが引数 `call` を使わない定義（58 個）には、その定義だけに `set_option linter.unusedVariables false in` をつける。
  引数の名前を `_call` に変える案は、定義の値のハッシュ（束縛の名前を含む）が変わるのでやめた

残したもの: `GenProof.lean`・`GenRangeError.lean`・`RecLazy.lean` の `linter.unusedSectionVars false`。直すには `omit` で
定理の引数を減らすことになり、定理の主張が変わるので、今回は触れていない。

## 4. どこからも参照されていない定理

`Specs/`・`FromRuby/` の外の、名前のついた定理のうち、ほかの定数の証明の項に現れないものは 499 本あった（検証のときの
約 340 本より多いのは、数え方を定理すべてに広げたため）。内訳は次のとおり。

| 分類 | 本数 | 扱い |
| --- | --- | --- |
| simp の集合（`simp`・`rubym` など）に入っている | 183 | 残す（simp が使う） |
| ツール・文書・テストが名前で参照している（主要定理・一般の仕様） | 214 | 残す |
| ほかのファイルの証明に名前が書かれている（`rfl` で示した等式は simp が使っても証明の項に残らない） | 50 | 残す |
| 上のどれでもない | 約 52 | 1 本ずつ見た |

最後の約 52 本のうち、意図して置いた一般の仕様（段階ごとの「〜の一般の仕様」とその場合分け）と、性質をそろえて並べた補題の
組（モデルの性質など）は残した。使われなくなった補助の補題 11 本を消した:
`lookup_restore_xyc'`・`lookup_filter_keys`・`normKey_isObj`・`normKey_notRef`・`heap_set_mid`・`env_lookup_filter2`・
`dispatchO_stop_iteration`・`numsPick_cons`・`conv_of_noRetO`・`spinelPromotion_ne_outOfFuel`・`hashGet_setHeap_self`。

## 主張が変わっていないことの照合

`scripts/statement-diff.sh`（基準は origin/main）の結果は PR の「定理の主張の変更」節に貼る。型や値が変わった定数はなく、
増えた名前は上に挙げた定理と `denote_unfold` の宣言、減った名前は消した補題 11 本。

## 信頼する基盤

`lean/SpinelRun.lean`（`spinel-sem lean-src`。生成物を作る部分）を変えたが、生成する定義の値は変わらない（statement-diff で照合）。
変わったのは等式の証明の書き方と、警告の設定の置き方だけ。意味論・`harness/ast.rb`・凍結した主張には触れていない。
