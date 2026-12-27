import SpinelSem.ChunkModel
import SpinelSem.ProcLemmas
import SpinelSem.WithIndexLemmas
import SpinelSem.YieldProtocol

/-!
# `chunk` の中心の繰り返し（`%chunk_p`）

docs/decisions/2026-12-04-yield-protocol.md。`xs.chunk { |x| key }` の Enumerator は、最後は配列の組み込みのメソッド `%chunk_p`
（意味論の `enumChunkPE`）を呼ぶ。`%chunk_p` は配列の要素を `each` で順に見て、Proc でキーを計算し、CRuby の enum.c の `chunk_ii` の
手順で区切りをためて、区切りが閉じるたびに新しい配列 `[キー, 要素の配列]` をブロックに渡す。このファイルは、`%chunk_p` が区切りの
モデル（`ChunkModel.lean`）どおりに動くことを、受け渡しの約束ごと（`YieldProtocol.lean`）の形で示す。

は、キーの範囲・ブロックの `break`・終わり方の違いごとに、ほぼ同じ 200〜450 行の証明が 6 本あった。ここでは
要素1つぶんの補題を切り出し、終わり方の違う 2 本だけを証明して、残りを系にしている（主張は変えていない）。

## 証明の組み立て

1. `chunkPBodyE`: `each` のブロックの中身（要素1つぶんの手順）に名前をつけたもの（`enumChunkPE_eq`）
2. `ChunkPInv`: 繰り返しの不変条件。先頭 `i` 個の要素を見たあと、閉じた区切り `(chunkAccK (kxs.take i)).2` はブロックに渡し終えていて
   （`J`）、ためている区切り `(chunkAccK (kxs.take i)).1` は変数 `%w`・`%s` とヒープの新しい配列にある（`ChunkCurK`）
3. `chunk_p_step`: **要素1つぶんの補題**。キーが `ChunkKey` の要素について、本体は不変条件を1つ進めるか、ブロックの `break` で止まる
4. `chunk_p_step_reserved`: キーが予約された Symbol の要素では、本体は `chunkReservedError` で止まる
5. 終わり方 2 通り
   - `arr_chunk_p_stopsK`: キーがすべて `ChunkKey` なら、最後まで進み、ためている区切りを渡して正常に終わる（`PackStopsW`）
   - `arr_chunk_p_errStopsK`: 途中のキーが予約された Symbol なら、そこで例外で止まる（`ChunkErrStopsW`）

## 系

| 定理 | キー | ブロックの `break` | 終わり方 | 何から従うか |
| --- | --- | --- | --- | --- |
| `arr_chunk_p_stopsK` | `ChunkKey` | してよい | 正常 | 上の 5 |
| `arr_chunk_p_yieldsK` | `ChunkKey` | しない | 正常 | `arr_chunk_p_stopsK` |
| `arr_chunk_p_stopsF` | `PlainKey` | してよい | 正常 | `arr_chunk_p_stopsK` |
| `arr_chunk_p_yieldsF`（`arr_chunk_p_yieldsF_of_K` も同じ主張） | `PlainKey` | しない | 正常 | `arr_chunk_p_stopsF` |
| `arr_chunk_p_yieldsW` | `PlainKey`（渡す値は `runR`） | しない | 正常 | `arr_chunk_p_yieldsF` |
| `arr_chunk_p_yields` | `PlainKey`（ブロックはヒープの末尾に足すだけ） | しない | 正常 | `arr_chunk_p_yieldsW` |
| `arr_chunk_p_errStopsK` | `ChunkKey` のあとに予約された Symbol | してよい | 例外 | 上の 5 |
| `arr_chunk_p_errK` | 同上 | しない | 例外 | `arr_chunk_p_errStopsK` |
-/

namespace SpinelSem

/-! ## ブロックに渡す値 -/

/-- `i` 番目に渡す値: ヒープ `H` の新しい配列 `[キー, 区切りの要素の配列]`。 -/
def runR (runs : List (Value × List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q r, v = .ref "Array" q ∧ arrGet H q = some [runs[i].1, .ref "Array" r] ∧ arrGet H r = some runs[i].2

/-- `runR` に、渡す配列 `[キー, 区切りの配列]` と区切りの配列がどちらも番地 `lo` 以降（呼び出しの中で新しく作ったもの）に
あることを足したもの。`to_a`・`select` が渡された値そのものを結果の配列に入れるとき、結果の配列の書き換えで中身が変わらないことに使う。 -/
def runRF (lo : Nat) (runs : List (Value × List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q r, v = .ref "Array" q ∧ lo ≤ q ∧ lo ≤ r ∧
    arrGet H q = some [runs[i].1, .ref "Array" r] ∧ arrGet H r = some runs[i].2

theorem runRF_runR {lo : Nat} {runs : List (Value × List Value)} {i : Nat} {H : Heap} {v : Value}
    (h : runRF lo runs i H v) : runR runs i H v := by
  obtain ⟨hi, q, r, h1, -, -, h2, h3⟩ := h
  exact ⟨hi, q, r, h1, h2, h3⟩

/-! ## キーの判定を計算する補題 -/

theorem plainKey_sym {v : Value} (hv : PlainKey v) (H : Heap) : isAVH H v "Symbol" = false := by
  rw [isAVH_reserved H _ (by decide)]
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> (try cases b) <;> rfl

theorem plainKey_nil {v : Value} (hv : PlainKey v) (H : Heap) : isAVH H v "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]
  rcases hv with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩ <;> (try cases b) <;> rfl

/-- キーどうしの `==` は値の等しさ。 -/
theorem plainKey_eq {v w : Value} (hv : PlainKey v) (hw : PlainKey w) (call : Callee) (c : Ctx) (st : St) :
    binopM call .eq w v c st = (.ok (.bool (decide (w = v))), st) := by
  rcases hw with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩
  · rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;> rw [binopM_int _ _ _ _ (plainKey_notRef (by simp [PlainKey]))] <;>
      simp [binop, binopO, evalBinOp, intBinOp, liftE, Value.isObj]
  · rw [binopM_bool]
    rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]
  · rw [binopM_str]
    rcases hv with ⟨m, rfl⟩ | ⟨b', rfl⟩ | ⟨s', rfl⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]

theorem isAVH_nil_nil (H : Heap) : isAVH H .nil "NilClass" = true := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_arr_nil (H : Heap) (q : Nat) : isAVH H (.ref "Array" q) "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_sym_symbol (H : Heap) (s : String) : isAVH H (.sym s) "Symbol" = true := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_sym_nilc (H : Heap) (s : String) : isAVH H (.sym s) "NilClass" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem isAVH_nil_symbol (H : Heap) : isAVH H .nil "Symbol" = false := by
  rw [isAVH_reserved H _ (by decide)]; rfl

theorem normKey_nilc {v : Value} (hv : NormKey v) (H : Heap) : isAVH H v "NilClass" = false := by
  rcases hv with hp | ⟨s, rfl, -⟩
  · exact plainKey_nil hp H
  · exact isAVH_sym_nilc H s

/-- ふつうのキーと Symbol の `==` は値の等しさ。 -/
theorem normKey_binop_sym {v : Value} (hv : NormKey v) (name : String) (c : Ctx) (st : St) :
    binop .eq v (.sym name) c st = (.ok (.bool (decide (v = .sym name))), st) := by
  rcases hv with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl, -⟩ <;>
    simp [binop, binopO, evalBinOp, liftE, Value.isObj]

/-- キーどうしの `==` は値の等しさ（`plainKey_eq` の、Symbol を含む形）。 -/
theorem normKey_eq {v w : Value} (hv : NormKey v) (hw : NormKey w) (call : Callee) (c : Ctx) (st : St) :
    binopM call .eq w v c st = (.ok (.bool (decide (w = v))), st) := by
  rcases hw with hwp | ⟨s, rfl, -⟩
  · rcases hv with hvp | ⟨s', rfl, -⟩
    · exact plainKey_eq hvp hwp call c st
    · rcases hwp with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s, rfl⟩
      · rw [binopM_int _ _ _ _ (by intro d y h; cases h)]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      · rw [binopM_bool]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      · rw [binopM_str]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
  · rw [binopM_sym]
    rcases hv with (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨s', rfl⟩) | ⟨s', rfl, -⟩ <;>
      simp [binop, binopO, evalBinOp, liftE, Value.isObj]

theorem dispatch_sym_to_s (call : Callee) (s : String) (c : Ctx) (st : St) :
    dispatch call (.sym s) "to_s" [] c st = (.ok (.str s), st) := by
  simp [dispatch, dispatchO, primSendO, runtimeName, evalSend, liftE]

theorem dispatch_str_index (call : Callee) (s : String) (i : Int) (c : Ctx) (st : St)
    (hi : inInt64 i = true := by decide) :
    dispatch call (.str s) "[]" [.int i] c st = (.ok (strIndex s i), st) := by
  rw [dispatch_str call s "[]" [.int i]]; simp [evalSend, liftE, hi]

/-- ふつうの Symbol の名前の先頭は `_` でない。 -/
theorem ordSym_index {s : String} (hs : OrdSym s) (mode : IntMode) :
    evalBinOp mode .eq (strIndex s 0) (.str "_") = .ok (.bool false) := by
  unfold strIndex
  cases hl : s.toList with
  | nil => simp [evalBinOp, Value.isObj]
  | cons ch rest =>
    have hc : ch ≠ '_' := by intro he; apply hs; simp [hl, he]
    have hne : String.singleton ch ≠ "_" := by
      intro he; apply hc
      have := congrArg String.toList he
      simpa using this
    simp [evalBinOp, Value.isObj, hne]

/-- `chunk` のキーが予約された Symbol のときの例外（enum.c の `chunk_ii` の `rb_raise(rb_eRuntimeError, ...)`）。 -/
def chunkReservedError : Error := .exc "RuntimeError" "symbols beginning with an underscore are reserved"

/-- 予約された Symbol の名前の先頭は `_`。 -/
theorem reservedSym_index {s : String} (hs : ReservedSym s) (mode : IntMode) :
    evalBinOp mode .eq (strIndex s 0) (.str "_") = .ok (.bool true) := by
  obtain ⟨h1, -, -⟩ := hs
  unfold strIndex
  cases hl : s.toList with
  | nil => simp [hl] at h1
  | cons ch rest =>
    have hc : ch = '_' := by simpa [hl] using h1
    subst hc
    simp [evalBinOp, Value.isObj]

/-! ## `%chunk_p` の本体 -/

theorem builtinEnumTarget_arrChunkP :
    builtinEnumTarget? "Array#%chunk_p&" = some (enumMethod "Array" chunkPName [cmpA] [] enumChunkPE, true) := by
  kernel_rfl

theorem lookup_restore_xyc {E0 : Env} (hx : List.lookup "%x" E0 = none) (hy : List.lookup "%y" E0 = none)
    (hc : List.lookup "%c" E0 = none) (E : Env) (z : String) :
    List.lookup z (restoreVars E0 ["%x", "%y", "%c"] E) = if z = "%x" ∨ z = "%y" ∨ z = "%c" then none else List.lookup z E := by
  simp only [restoreVars, hx, hy, hc]
  by_cases h3 : z = "%c"
  · subst h3; rw [lookup_filter_self]; simp
  · rw [lookup_filter_ne _ h3]
    by_cases h2 : z = "%y"
    · subst h2; rw [lookup_filter_self]; simp
    · rw [lookup_filter_ne _ h2]
      by_cases h1 : z = "%x"
      · subst h1; rw [lookup_filter_self]; simp
      · rw [lookup_filter_ne _ h1]; simp [h1, h2, h3]

/-- `%chunk_p` が配列の要素ごとに動かす本体（`enumChunkPE` の `each` のブロックの中身）。 -/
def chunkPBodyE : Expr :=
  let flush := Expr.ite (.isA (.var enumS) "NilClass") .nil (.yield [.arr [.var enumW, .var enumS]])
  .seq (.assign enumY (enumProcCallE [.var enumX]))
    (.ite (symIsE (.var enumY) "_alone")
      (enumSeqs [flush, .yield [.arr [.sym "_alone", .arr [.var enumX]]], .assign enumS .nil])
      (.ite (.orOp (.isA (.var enumY) "NilClass") (symIsE (.var enumY) "_separator"))
        (.seq flush (.assign enumS .nil))
        (.ite (.andOp (.isA (.var enumY) "Symbol") (.binop .eq (.send (.send (.var enumY) "to_s" []) "[]" [.int 0]) (.str "_")))
          (.raiseC "RuntimeError" (.str "symbols beginning with an underscore are reserved"))
          (.ite (.isA (.var enumS) "NilClass") (.seq (.assign enumW (.var enumY)) (.assign enumS (.arr [.var enumX])))
            (.ite (.opCall .eq (.var enumW) (.var enumY)) (enumPushE enumS (.var enumX))
              (enumSeqs [flush, .assign enumW (.var enumY), .assign enumS (.arr [.var enumX])]))))))

theorem enumChunkPE_eq : enumChunkPE = enumSeqs [.assign enumS .nil, .assign enumW .nil, enumEachE chunkPBodyE,
    .ite (.isA (.var enumS) "NilClass") .nil (.yield [.arr [.var enumW, .var enumS]]), .nil] := rfl

theorem chunkPBodyE_hasProcRet : chunkPBodyE.hasProcRet = false := by decide

/-! ## 不変条件と、要素1つぶんの補題 -/

/-- `%chunk_p` の本体の、ためている区切りの状態: ためていなければ変数 `%s` は nil。ためていれば、`%w` がそのキー（`NormKey`）で、
`%s` は番地 `L` 以降の配列で、中身がその区切りの要素。 -/
def ChunkCurK : Option (Value × List Value) → Nat → St → Prop
  | none, _, s => List.lookup enumS s.env = some .nil
  | some (wk, run), L, s => NormKey wk ∧ List.lookup enumW s.env = some wk ∧
      ∃ q, List.lookup enumS s.env = some (.ref "Array" q) ∧ L ≤ q ∧ arrGet s.heap q = some run

/-- `%chunk_p` の繰り返しの不変条件: 先頭 `i` 個の要素を見たあとの状態 `s`。 -/
structure ChunkPInv (W : Nat → Prop) (h : Heap) (b p : Nat) (ys : List Value) (kxs : List (Value × Value))
    (J : Nat → St → Prop) (i : Nat) (s : St) : Prop where
  arr : arrGet s.heap b = some ys
  self : List.lookup selfKey s.env = some (.ref "Array" b)
  proc : List.lookup cmpA s.env = some (.ref "Proc" p)
  marker : List.lookup blockMarker s.env = some (.bool true)
  x : List.lookup enumX s.env = none
  y : List.lookup enumY s.env = none
  c : List.lookup cmpVar s.env = none
  runs : ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAccK (kxs.take i)).2.length { s with heap := H0 } ∧
    ChunkCurK (chunkAccK (kxs.take i)).1 H0.length s

/-- 不変条件を組み立て直す: 要素1つぶんの本体のあとの状態 `s'` の環境が、前の状態 `s` の環境に本体の代入（`E'`）をして、ブロックの変数
`%x`・`%y`・`%c` を後始末したものなら、変数の表についての条件（`self`・Proc・ブロックの印・ブロックの変数がないこと）は前の不変条件から従う。
残るのは、配列 `ys` がそのままであること（`harr`）と、区切りについての条件（`hruns`）だけ。`chunk_p_step` の場合分けのそれぞれで使う。 -/
theorem ChunkPInv.of_env {W : Nat → Prop} {h : Heap} {b p : Nat} {ys : List Value} {kxs : List (Value × Value)}
    {J : Nat → St → Prop} {i j : Nat} {s s' : St} {E' : Env} (hI : ChunkPInv W h b p ys kxs J i s)
    (hs' : s'.env = restoreVars s.env ["%x", "%y", "%c"] E')
    (h1 : List.lookup selfKey E' = List.lookup selfKey s.env) (h2 : List.lookup cmpA E' = List.lookup cmpA s.env)
    (h3 : List.lookup blockMarker E' = List.lookup blockMarker s.env)
    (harr : arrGet s'.heap b = some ys)
    (hruns : ∃ H0 t, s'.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (chunkAccK (kxs.take j)).2.length { s' with heap := H0 } ∧
      ChunkCurK (chunkAccK (kxs.take j)).1 H0.length s') :
    ChunkPInv W h b p ys kxs J j s' := by
  obtain ⟨-, hself, ha', hm, hx, hyv, hcv, -⟩ := hI
  simp only [enumX, enumY, cmpVar] at hx hyv hcv
  refine ⟨harr, ?_, ?_, ?_, ?_, ?_, ?_, hruns⟩ <;> rw [hs', lookup_restore_xyc hx hyv hcv]
  · rw [h1, hself]; simp [selfKey]
  · rw [h2, ha']; simp [cmpA]
  · rw [h3, hm]; simp [blockMarker]
  · simp [enumX]
  · simp [enumY]
  · simp [cmpVar]

/-- ためていた区切りを閉じて外のブロックに渡すところ: ためていた区切り `(wk, run)`（要素の配列は番地 `q`）が、渡す区切りの列 `L` の
`acc.length` 番目なら（`hrest`）、ヒープの末尾に組 `[wk, 配列]` を作った状態は、外のブロックの仕様 `hy` の前提を満たす。
`P` は `hy` の結論（値を返すか `break` するか）で、形は問わない。`chunk_p_step` の3か所と、繰り返しのあとの最後の区切りで使う。 -/
theorem chunkP_flush {W : Nat → Prop} {h : Heap} {L : List (Value × List Value)} {J : Nat → St → Prop}
    {P : Nat → St → Value → Prop} {s : St} {H0 t : Heap} {acc rest : List (Value × List Value)} {wk : Value}
    {run : List Value} {q : Nat} (E : Env)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hy : ∀ j (_ : j < L.length) s v, J j s → HeapUpd W h s.heap → runRF h.length L j s.heap v → P j s v)
    (hH : s.heap = H0 ++ t) (hext : HeapUpd W h s.heap) (hJs : J acc.length { s with heap := H0 })
    (hrest : L = acc ++ (wk, run) :: rest) (hq : h.length ≤ q) (hqa : arrGet s.heap q = some run) :
    P acc.length (St.mk E s.out (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) (.ref "Array" s.heap.length) := by
  have hlt : acc.length < L.length := by rw [hrest]; simp
  have hget : L[acc.length] = (wk, run) := by simp [hrest]
  have hJ2 : J acc.length (St.mk E s.out (s.heap ++ [.arr [wk, .ref "Array" q]]) s.frames) := by
    have := hJh _ _ (t ++ [.arr [wk, .ref "Array" q]]) hJs
    have := hJe _ _ E this
    simpa [hH] using this
  exact hy _ hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _))
    ⟨hlt, s.heap.length, q, rfl, hext.1, hq, by simp [hget], by rw [hget]; exact arrGet_append_list hqa _⟩

/-- **要素1つぶんの補題**: `i` 番目の要素 `ys[i]` のキー（Proc の値）が `κ`（`ChunkKey`）なら、`%chunk_p` の `each` のブロックの本体は、
不変条件 `ChunkPInv` を `i` から `i + 1` に進めるか、外のブロック `y` の `break` で止まる。

- `kxs` はキーと要素の組の列で、`i` 番目が `(κ, ys[i])`（後ろの要素のキーは求めない）
- `L` は外のブロックに渡す区切りの列で、`i + 1` 個を見たあとに閉じている区切りを先頭に持つ（`hL`）。正常に終わる形では全体の区切り
  `chunkRunsK kxs`、例外で止まる形では閉じた区切りだけ `(chunkAccK kxs).2` にする
- `hy` は外のブロックの仕様（`PackStopsW` のブロックの条件。`break` の行き先の深さは使わない） -/
theorem chunk_p_step {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {kxs : List (Value × Value)} {L : List (Value × List Value)} {y : Blk} {J : Nat → St → Prop} {Q : Error → St → Prop}
    {i : Nat} {κ : Value} {s : St}
    (hbW : ¬ W b) (ha : arrGet h b = some ys) (hi : i < ys.length) (hik : i < kxs.length) (hki : kxs[i] = (κ, ys[i]))
    (hkey : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok κ, s))
    (hκ : ChunkKey κ) (hL : ∃ rest, L = (chunkAccK (kxs.take (i + 1))).2 ++ rest)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hy : ∀ j (_ : j < L.length) s v, J j s → HeapUpd W h s.heap → runRF h.length L j s.heap v →
      (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }))
    (hI : ChunkPInv W h b p ys kxs J i s) :
    (∃ v s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) chunkPBodyE)).run [ys[i]]
        { c with blk := some y } s = (.ok v, s') ∧ ChunkPInv W h b p ys kxs J (i + 1) s') ∨
    (∃ e s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) chunkPBodyE)).run [ys[i]]
        { c with blk := some y } s = (.error e, s') ∧ (∃ d w, e = .brkOut d w) ∧ Q e s') := by
  have hI0 := hI
  obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
  simp only [chunkPBodyE, enumSeqs, enumProcCallE, symIsE, enumPushE]
  simp [rubym, denote, cmpA, enumS, enumW]
  have hm1 : List.lookup blockMarker (s.env.set enumX ys[i]) = some (.bool true) := by
    rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
  have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
      { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
      (.ok κ, { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
    simp only [cmpA] at ha'
    rw [Env.lookup_of_lookup ha', dispatch_proc]
    exact hkey k _ _ rfl hext
  simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
    Env.lookup_set_self, var, hdisp]
  rcases (show NormKey κ ∨ DropKey κ ∨ κ = .sym "_alone" from
    hκ.imp_right (fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr))) with hN | hD | hal
  · rcases id hN with hp | ⟨sn, hsk, hos⟩
    case' inl => simp [plainKey_sym hp, plainKey_nil hp]
    case' inr =>
      have hS : ∀ H, isAVH H κ "Symbol" = true := fun H => by rw [hsk]; exact isAVH_sym_symbol H sn
      have hts : ∀ call c st, dispatch call κ "to_s" [] c st = (.ok (.str sn), st) := fun call c st => by
        rw [hsk]; exact dispatch_sym_to_s call sn c st
      simp [hS, hts, normKey_binop_sym hN, normKey_ne_alone hN, normKey_ne_sep hN, normKey_nilc hN, dispatch_str_index,
        binop_r_str, ordSym_index hos, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
    all_goals
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hsucc := chunkAccK_take_succ kxs i hik
      rw [hki] at hsucc
      generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        left
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
        have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
        refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
          (by simp [lookup_set_ne, blockMarker]) (arrGet_append_list hb _) ⟨H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
        · rw [hsucc]; exact hJe _ _ _ hJs
        · rw [hsucc]
          simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
          refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_self, enumS], hL, ?_⟩
          simp [arrGet]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hbq : b ≠ q := by omega
        have hql : q < s.heap.length := arrGet_lt hqa
        simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil, normKey_eq hN hwk]
        rw [chunkStepK_norm _ hN] at hsucc; simp only [chunkStep] at hsucc
        by_cases hk : wk = κ
        · left
          subst hk
          simp only [ite_true] at hsucc
          have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
              (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
            intro E; simp [arraySendO, hqa, St.setHeap]
          simp [Env.lookup_set_of_ne, Env.lookup_set_self, hs0, dispatch_array, hpush]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
          refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
            (by simp [lookup_set_ne, blockMarker]) (by rw [arrGet_set_ne hbq.symm]; exact hb) ⟨H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
          · rw [hsucc]; exact hJe _ _ _ hJs
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
            refine ⟨hwk, by simpa [lookup_set_ne, enumW] using hw, q, by simpa [lookup_set_ne, enumS] using hsq, hq, ?_⟩
            exact arrGet_set_self hql _
        · simp only [hk, ite_false] at hsucc
          have hdk : decide (wk = κ) = false := by simp [hk]
          simp [hk, Env.lookup_set_of_ne, hs0, hw0, isAVH_arr_nil]
          have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" κ) = some (.bool true) := by
            simpa [lookup_set_ne, blockMarker] using hm
          obtain ⟨rest, hrest⟩ := hL
          rw [hsucc] at hrest
          rcases chunkP_flush ((s.env.set "%x" ys[i]).set "%y" κ) hJe hJh hy hH hext hJs (rest := _) (by simpa using hrest)
              (by omega) hqa with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, hQ3⟩
          rotate_left
          · right
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO]
            exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3 _⟩
          left
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
            (by simp [lookup_set_ne, blockMarker]) (arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _) ⟨s3.heap, [.arr [ys[i]]], rfl,
            (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
          · rw [hsucc]; simpa using hJe _ _ _ hJ3
          · rw [hsucc]
            simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
            refine ⟨hN, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
              by simp [lookup_set_self, enumS], Nat.le_refl _, ?_⟩
            simp [arrGet]
  · rcases id hD with hnil | hsep
    case' inl =>
      have hn1 : ∀ H, isAVH H κ "NilClass" = true := fun H => by rw [hnil]; exact isAVH_nil_nil H
      have hn2 : ∀ H, isAVH H κ "Symbol" = false := fun H => by rw [hnil]; exact isAVH_nil_symbol H
      simp [hn1, hn2]
    case' inr =>
      have hn1 : ∀ H, isAVH H κ "NilClass" = false := fun H => by rw [hsep]; exact isAVH_sym_nilc H _
      have hn2 : ∀ H, isAVH H κ "Symbol" = true := fun H => by rw [hsep]; exact isAVH_sym_symbol H _
      have hb1 : ∀ c st, binop .eq κ (.sym "_alone") c st = (.ok (.bool false), st) := fun c st => by
        rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      have hb2 : ∀ c st, binop .eq κ (.sym "_separator") c st = (.ok (.bool true), st) := fun c st => by
        rw [hsep]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
      simp [hn1, hn2, hb1, hb2, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
    all_goals
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hsucc := chunkAccK_take_succ kxs i hik
      rw [hki] at hsucc
      generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
      obtain ⟨cur, acc⟩ := cs
      simp only [chunkStepK, hD, ite_true] at hsucc
      cases cur with
      | none =>
        left
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [hs0, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
          (by simp [lookup_set_ne, blockMarker]) hb ⟨H0, t, hH, hH0, ?_, ?_⟩
        · rw [hsucc]; simpa using hJe _ _ _ hJs
        · rw [hsucc]
          simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
          simp [lookup_set_self, enumS]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hql : q < s.heap.length := arrGet_lt hqa
        simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
        have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" κ) = some (.bool true) := by
          simpa [lookup_set_ne, blockMarker] using hm
        obtain ⟨rest, hrest⟩ := hL
        rw [hsucc] at hrest
        rcases chunkP_flush ((s.env.set "%x" ys[i]).set "%y" κ) hJe hJh hy hH hext hJs (rest := _) (by simpa using hrest)
            (by omega) hqa with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, hQ3⟩
        rotate_left
        · right
          simp only [yieldM, yieldO, hm2, hy3]
          simp [bindO]
          exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3 _⟩
        left
        simp only [yieldM, yieldO, hm2, hy3]
        simp [bindO, he3]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
          (by simp [lookup_set_ne, blockMarker]) (hu3.arrGet hbW (arrGet_append_list hb _)) ⟨s3.heap, [], by simp,
          (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
        · rw [hsucc]; simpa using hJe _ _ _ hJ3
        · rw [hsucc]
          simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
          simp [lookup_set_self, enumS]
  · have hn1 : ∀ H, isAVH H κ "NilClass" = false := fun H => by rw [hal]; exact isAVH_sym_nilc H _
    have hn2 : ∀ H, isAVH H κ "Symbol" = true := fun H => by rw [hal]; exact isAVH_sym_symbol H _
    have hb1 : ∀ c st, binop .eq κ (.sym "_alone") c st = (.ok (.bool true), st) := fun c st => by
      rw [hal]; simp [binop, binopO, evalBinOp, liftE, Value.isObj]
    have hnD : ¬ DropKey κ := by rw [hal]; simp [DropKey]
    simp [hn2, hb1, Env.lookup_set_self, Env.lookup_set_of_ne, liftE, bindO_ok]
    simp only [enumX, enumY, cmpVar] at hx hyv hcv
    have hsucc := chunkAccK_take_succ kxs i hik
    rw [hki] at hsucc
    generalize hcs : chunkAccK (kxs.take i) = cs at hJs hcur hsucc
    obtain ⟨cur, acc⟩ := cs
    simp only [chunkStepK] at hsucc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnD), ite_eq_left_of_eq_true _ _ (eq_true hal)] at hsucc
    cases cur with
    | none =>
      have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
      simp [hs0, isAVH_nil_nil, arrLit, allocO]
      have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" κ) = some (.bool true) := by
        simpa [lookup_set_ne, blockMarker] using hm
      have hruns : ∃ rest, L = acc ++ [(.sym "_alone", [ys[i]])] ++ rest := by
        obtain ⟨rest, hrest⟩ := hL
        rw [hsucc] at hrest
        exact ⟨rest, by simpa using hrest⟩
      obtain ⟨rest, hrest⟩ := hruns
      have hlt : acc.length < (L).length := by rw [hrest]; simp
      have hget : (L)[acc.length] = (.sym "_alone", [ys[i]]) := by
        simp only [hrest, List.append_assoc, List.singleton_append]; simp
      have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" κ) s.out
          (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) s.frames) := by
        have := hJh _ _ (t ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) hJs
        have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" κ) this
        simpa [hH] using this
      have hR : runRF h.length (L) acc.length
          (s.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s.heap.length]]) (.ref "Array" (s.heap.length + 1)) :=
        ⟨hlt, s.heap.length + 1, s.heap.length, rfl, by have := hext.1; omega, hext.1,
          by simp [hget, arrGet], by simp [hget, arrGet]⟩
      rcases hy acc.length hlt _ _ hJ2 (hext.trans (HeapUpd.append _ _ _)) hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, hQ3⟩
      rotate_left
      · right
        simp only [yieldM, yieldO, hm2, hy3]
        simp [bindO]
        exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3 _⟩
      left
      simp only [yieldM, yieldO, hm2, hy3]
      simp [bindO, he3]
      refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
      refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
        (by simp [lookup_set_ne, blockMarker]) (hu3.arrGet hbW (arrGet_append_list hb _)) ⟨s3.heap, [], by simp,
        (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_, ?_⟩
      · rw [hsucc]; simpa using hJe _ _ _ hJ3
      · rw [hsucc]
        simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
        simp [lookup_set_self, enumS]
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      have hw0 : s.env.lookup "%w" = wk := Env.lookup_of_lookup hw
      have hbl : b < h.length := arrGet_lt ha
      have hH0l : h.length ≤ H0.length := hH0.1
      have hql : q < s.heap.length := arrGet_lt hqa
      simp [hs0, hw0, arrLit, allocO, isAVH_arr_nil]
      have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" κ) = some (.bool true) := by
        simpa [lookup_set_ne, blockMarker] using hm
      have hruns : ∃ rest, L = acc ++ [(wk, run), (.sym "_alone", [ys[i]])] ++ rest := by
        obtain ⟨rest, hrest⟩ := hL
        rw [hsucc] at hrest
        exact ⟨rest, by simpa using hrest⟩
      obtain ⟨rest, hrest⟩ := hruns
      have hlt2 : acc.length + 1 < (L).length := by rw [hrest]; simp
      have hget2 : (L)[acc.length + 1] = (.sym "_alone", [ys[i]]) := by
        simp only [hrest, List.append_assoc]; simp
      rcases chunkP_flush ((s.env.set "%x" ys[i]).set "%y" κ) hJe hJh hy hH hext hJs (rest := _) (by simpa using hrest)
          (by omega) hqa with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, hQ3⟩
      rotate_left
      · right
        simp only [yieldM, yieldO, hm2, hy3]
        simp [bindO]
        exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d3, w3, rfl⟩, hQ3 _⟩
      simp only [yieldM, yieldO, hm2, hy3]
      simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self]
      have hext3 : HeapUpd W h s3.heap := (hext.trans (HeapUpd.append _ _ _)).trans hu3
      have hJ4 : J (acc.length + 1) (St.mk ((s.env.set "%x" ys[i]).set "%y" κ) s3.out
          (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]]) s3.frames) := by
        have := hJh _ _ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]] hJ3
        have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" κ) this
        simpa using this
      have hR2 : runRF h.length (L) (acc.length + 1)
          (s3.heap ++ [.arr [ys[i]], .arr [.sym "_alone", .ref "Array" s3.heap.length]])
          (.ref "Array" (s3.heap.length + 1)) :=
        ⟨hlt2, s3.heap.length + 1, s3.heap.length, rfl, by have := hext3.1; omega, hext3.1,
          by simp [hget2, arrGet], by simp [hget2, arrGet]⟩
      rcases hy (acc.length + 1) hlt2 _ _ hJ4 (hext3.trans (HeapUpd.append _ _ _)) hR2 with ⟨v5, s5, hy5, he5, hu5, hJ5⟩ | ⟨d5, w5, s5, hy5, hQ5⟩
      rotate_left
      · right
        simp [hm2, hy5]
        exact ⟨_, _, ⟨rfl, rfl⟩, ⟨d5, w5, rfl⟩, hQ5 _⟩
      left
      simp [hm2, hy5, he5]
      refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
      refine ChunkPInv.of_env hI0 rfl (by simp [lookup_set_ne, selfKey]) (by simp [lookup_set_ne, cmpA])
        (by simp [lookup_set_ne, blockMarker]) (hu5.arrGet hbW (arrGet_append_list (hu3.arrGet hbW (arrGet_append_list hb _)) _)) ⟨s5.heap, [], by simp,
        (hext3.trans (HeapUpd.append _ _ _)).trans hu5, ?_, ?_⟩
      · rw [hsucc]; simpa using hJe _ _ _ hJ5
      · rw [hsucc]
        simp only [ChunkCurK, lookup_restore_xyc hx hyv hcv]
        simp [lookup_set_self, enumS]

/-- 予約された Symbol のキーの要素: 本体は `chunkReservedError` で止まる（区切りは渡さない）。 -/
theorem chunk_p_step_reserved {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {kxs : List (Value × Value)} {y : Blk} {J : Nat → St → Prop} {i : Nat} {r : String} {s : St}
    (hi : i < ys.length)
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (.sym r), s))
    (hr : ReservedSym r)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hI : ChunkPInv W h b p ys kxs J i s) :
    ∃ e s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) chunkPBodyE)).run [ys[i]]
        { c with blk := some y } s = (.error e, s') ∧ e = chunkReservedError ∧ HeapUpd W h s'.heap ∧
      J (chunkAccK (kxs.take i)).2.length s' := by
  obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
  simp only [chunkPBodyE, enumSeqs, enumProcCallE, symIsE, enumPushE]
  simp [rubym, denote, cmpA, enumS, enumW]
  have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
  have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
      { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
      (.ok (.sym r), { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
    simp only [cmpA] at ha'
    rw [Env.lookup_of_lookup ha', dispatch_proc]
    exact hkeyr k _ _ rfl hext
  simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
    Env.lookup_set_self, var, hdisp]
  have hb1 : ∀ c st, binop .eq (.sym r) (.sym "_alone") c st = (.ok (.bool false), st) := fun c st => by
    simp [binop, binopO, evalBinOp, liftE, Value.isObj, hr.2.1]
  have hb2 : ∀ c st, binop .eq (.sym r) (.sym "_separator") c st = (.ok (.bool false), st) := fun c st => by
    simp [binop, binopO, evalBinOp, liftE, Value.isObj, hr.2.2]
  simp [isAVH_sym_symbol, isAVH_sym_nilc, dispatch_sym_to_s, dispatch_str_index, binop_r_str, reservedSym_index hr,
    liftE, bindO_ok, hr.2.1, hr.2.2]
  refine ⟨_, _, ⟨rfl, rfl⟩, rfl, hext, ?_⟩
  have := hJe _ _ (restoreVars s.env ["%x", "%y", "%c"] ((s.env.set "%x" ys[i]).set "%y" (Value.sym r)))
    (hJh _ _ t hJs)
  simpa [← hH] using this

/-- **`%chunk_p` がその要素で止まる理由**: 要素 `x` を受けた Proc `p` が、予約された Symbol のキーを返す（止まる失敗は
`chunkReservedError`）か、Proc そのものが Ruby の例外 `E` を起こす（出力は変えず、ヒープは末尾に足すだけ）。どちらの場合も、
`%chunk_p` はそれまでに閉じた区切りを渡したあと `E` で止まる（`chunk_p_step_stop`）。 -/
def ChunkStop (W : Nat → Prop) (ms : Methods) (mode : IntMode) (h : Heap) (p : Nat) (x : Value) (E : Error) : Prop :=
  (∃ r, ReservedSym r ∧ E = chunkReservedError ∧ ∀ k' (c' : Ctx) (s : St), c'.mode = mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, x] c' s = (.ok (.sym r), s)) ∨
  (∃ cl msg rv, E = .exc cl msg rv ∧ ∀ k' (c' : Ctx) (s : St), c'.mode = mode → HeapUpd W h s.heap →
      ∃ s', table ms (k' + 1) procCallName [.ref "Proc" p, x] c' s = (.error E, s') ∧ s'.out = s.out ∧
        ∃ t, s'.heap = s.heap ++ t)

/-- 予約された Symbol のキーを返す Proc は `ChunkStop`。 -/
theorem ChunkStop.reserved {W : Nat → Prop} {ms : Methods} {mode : IntMode} {h : Heap} {p : Nat} {x : Value} {r : String}
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, x] c' s = (.ok (.sym r), s)) (hr : ReservedSym r) :
    ChunkStop W ms mode h p x chunkReservedError :=
  .inl ⟨r, hr, rfl, hkeyr⟩

/-- 呼び出しの状態の前提を取りかえる（書き換えてよい番地を狭める・結果の配列を先に作ったヒープにする）。 -/
theorem ChunkStop.of_upd {W W' : Nat → Prop} {ms : Methods} {mode : IntMode} {h h' : Heap} {p : Nat} {x : Value} {E : Error}
    (hu : ∀ H, HeapUpd W' h' H → HeapUpd W h H) (hs : ChunkStop W ms mode h p x E) : ChunkStop W' ms mode h' p x E := by
  rcases hs with ⟨r, hr, hE, hk⟩ | ⟨cl, msg, rv, hE, hk⟩
  · exact .inl ⟨r, hr, hE, fun k' c' s hm h1 => hk k' c' s hm (hu _ h1)⟩
  · exact .inr ⟨cl, msg, rv, hE, fun k' c' s hm h1 => hk k' c' s hm (hu _ h1)⟩

/-- **止まる要素**: `i` 番目の要素で `%chunk_p` が止まる（`ChunkStop`）なら、本体はそれまでに閉じた区切りを渡したところの状態で
`E` を返して止まる（区切りは渡さない）。止まったときの状態は、ローカル変数と呼び出し元の変数の積みを除いて `J` を満たす。 -/
theorem chunk_p_step_stop {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {kxs : List (Value × Value)} {y : Blk} {J : Nat → St → Prop} {i : Nat} {E : Error} {s : St}
    (hi : i < ys.length) (hstop : ChunkStop W ms c.mode h p ys[i] E)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hI : ChunkPInv W h b p ys kxs J i s) :
    ∃ s', (blockM [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 1)) chunkPBodyE)).run [ys[i]]
        { c with blk := some y } s = (.error E, s') ∧ HeapUpd W h s'.heap ∧
      ∃ (e : Env) (F : List Env), J (chunkAccK (kxs.take i)).2.length { s' with env := e, frames := F } := by
  rcases hstop with ⟨r, hr, rfl, hkeyr⟩ | ⟨cl, msg, rv, rfl, herr⟩
  · obtain ⟨e, s', hrun, rfl, hh, hJ⟩ := chunk_p_step_reserved (k := k) (y := y) hi hkeyr hr hJe hJh hI
    exact ⟨s', hrun, hh, s'.env, s'.frames, by simpa using hJ⟩
  obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
  simp only [chunkPBodyE, enumSeqs, enumProcCallE, symIsE, enumPushE]
  simp [rubym, denote, cmpA, enumS, enumW]
  have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
  obtain ⟨s2, hcall, hout, t2, ht2⟩ := herr k { mode := c.mode, fuel := c.fuel, blk := some y }
    { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } rfl hext
  have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i]] { mode := c.mode, fuel := c.fuel, blk := some y }
      { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } = (.error (.exc cl msg rv), s2) := by
    simp only [cmpA] at ha'
    rw [Env.lookup_of_lookup ha', dispatch_proc]
    exact hcall
  simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
    Env.lookup_set_self, var, hdisp]
  refine ⟨?_, s.env, s.frames, ?_⟩
  · rw [ht2]; exact hext.trans (HeapUpd.append _ _ _)
  · have := hJe _ _ s.env (hJh _ _ (t ++ t2) hJs)
    simpa [hout, ht2, hH] using this

/-! ## 終わり方 2 通り -/

/-- **`%chunk_p` の一般の仕様（正常に終わる形）**: 番地 `b` の配列 `ys` の要素のキー（Proc `p` の値）が `ks` で、どれも `ChunkKey` なら、
`xs.%chunk_p(pr)` は区切り `chunkRunsK (ks.zip ys)` を順に、新しい番地に作った配列 `[キー, 要素の配列]`（`runRF`）としてブロックに渡す。
ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい（`PackStopsW`）。Proc は状態を変えないもの（`hkey`）。 -/
theorem arr_chunk_p_stopsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkPE_eq, enumSeqs, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, chunkPBodyE_hasProcRet]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .ok .nil ∧ HeapUpd W h S.heap ∧ J (chunkRunsK (ks.zip ys)).length S) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let kxs := ks.zip ys
    have hstep : ∀ i (hi : i < ys.length) s, ChunkPInv W h b p ys kxs J i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ ChunkPInv W h b p ys kxs J (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ (∃ d w, e = .brkOut d w) ∧ Q e s') := by
      intro i hi s hI
      subst hBK
      have hil : i < ks.length := by omega
      exact chunk_p_step hbW ha hi (by simp [kxs, hlen]; omega) (by simp [kxs]) (hkey i hi) (hck _ (List.getElem_mem hil))
        (chunkAccK_take_prefix kxs (i + 1)) hJe hJh
        (fun j hj s v hJ hs hR => (hy j hj s v hJ hs hR).imp_right fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) hI
    have h0 : ChunkPInv W h b p ys kxs J 0
        { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
            ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAccK] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) (ChunkPInv W h b p ys kxs J) (fun e s => (∃ d w, e = .brkOut d w) ∧ Q e s)
        (fun i s hI => hI.arr) hstep hfuel h0
      with ⟨s', hloop, hI⟩ | ⟨e, s', hloop, ⟨d, w, rfl⟩, hQ⟩
    rotate_left
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      simp [bindO, brkResult]
      exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    have htk : kxs.take ys.length = kxs := List.take_of_length_le (by simp [kxs, hlen])
    rw [htk] at hJs hcur
    generalize hcs : chunkAccK kxs = cs at hJs hcur
    have hruns : chunkRunsK kxs = cs.2 ++ cs.1.toList := by simp [chunkRunsK, hcs]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hext, ?_⟩⟩
      have := hJh _ _ t hJs
      show J (chunkRunsK kxs).length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var, arrLit, allocO]
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      have hw0 : s'.env.lookup "%w" = wk := Env.lookup_of_lookup hw
      rw [hs0, hw0]
      have hruns' : chunkRunsK kxs = acc ++ [(wk, run)] := by simpa using hruns
      rcases chunkP_flush s'.env hJe hJh hy hH hext hJs (rest := []) hruns' (by have := hH0.1; omega) hqa with
        ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
      rotate_left
      · simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO]
        exact ⟨_, _, rfl, .inr ⟨d3, w3, rfl, hQ3 _⟩⟩
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, _, rfl, .inl ⟨rfl, (hext.trans (HeapUpd.append _ _ _)).trans hu3, ?_⟩⟩
      show J (chunkRunsK kxs).length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨⟨_, rfl⟩, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **`%chunk_p` の一般の仕様（途中の要素で止まる形）**: 番地 `b` の配列 `ys` の先頭の `ks.length` 個のキーが `ChunkKey` で、
次の要素で止まる（`ChunkStop`: キーが予約された Symbol か、Proc が例外 `E` を起こす）なら、それまでに閉じた区切り
`(chunkAccK (ks.zip ys)).2` を順にブロックに渡したあと、`E` で止まる。ためている途中の区切りは渡さず、後ろの要素のキーは求めない。
ブロックは `break` で抜けてもよい（`ChunkErrStopsW`）。 -/
theorem arr_chunk_p_errStopsG {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {E : Error}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hstop : ChunkStop W ms c.mode h p ys[ks.length] E) (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkErrStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) E := by
  intro y st J Q _ hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  dsimp only
  rw [table_succ]
  simp only [blockName, methodKey, chunkPName, Methods.find?] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_arrChunkP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkPE_eq, enumSeqs, enumEachE,
    Expr.hasProcRet, Expr.hasProcRetList, chunkPBodyE_hasProcRet]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((r = .error E ∧ HeapUpd W h S.heap ∧
          ∃ (e : Env) (F : List Env), J (chunkAccK (ks.zip ys)).2.length { S with env := e, frames := F }) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let kxs := ks.zip ys
    let I : Nat → St → Prop := fun i s => i ≤ ks.length ∧ ChunkPInv W h b p ys kxs J i s
    let Q' : Error → St → Prop := fun e s => (e = E ∧ HeapUpd W h s.heap ∧
        ∃ (e : Env) (F : List Env), J (chunkAccK kxs).2.length { s with env := e, frames := F }) ∨
      ((∃ d w, e = .brkOut d w) ∧ Q e s)
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ Q' e s') := by
      intro i hi s ⟨hij, hI⟩
      subst hBK
      by_cases hle : ks.length ≤ i
      · have hij' : i = ks.length := by omega
        subst hij'
        obtain ⟨s', hrun, hh, hJ⟩ := chunk_p_step_stop (c := c) (k := k) (y := y) hi hstop hJe hJh hI
        have htk : kxs.take ks.length = kxs := List.take_of_length_le (by simp [kxs]; omega)
        rw [htk] at hJ
        exact .inr ⟨_, _, hrun, .inl ⟨rfl, hh, hJ⟩⟩
      · have hil : i < ks.length := by omega
        rcases chunk_p_step (c := c) (k := k) hbW ha hi (by simp [kxs]; omega) (by simp [kxs]) (hkey i hil)
            (hck _ (List.getElem_mem hil)) (chunkAccK_take_acc_prefix kxs (i + 1)) hJe hJh
            (fun j hj s v hJ hs hR => (hy j hj s v hJ hs hR).imp_right fun ⟨d, w, s', h1, _, h3⟩ => ⟨d, w, s', h1, h3⟩) hI
          with ⟨v, s', hrun, hI'⟩ | ⟨e, s', hrun, hbrk, hQ⟩
        · exact .inl ⟨v, s', hrun, by omega, hI'⟩
        · exact .inr ⟨e, s', hrun, .inr ⟨hbrk, hQ⟩⟩
    have h0 : I 0 { env := [("%w", Value.nil), ("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨Nat.zero_le _, hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [chunkAccK] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I Q' (fun i s hI => hI.2.arr) hstep hfuel h0 with ⟨s', -, hI⟩ | ⟨e, s', hloop, hQ⟩
    · exact absurd hI.1 (by omega)
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      rcases hQ with ⟨rfl, hh, hJ⟩ | ⟨⟨d, w, rfl⟩, hQ⟩
      · rcases hstop with ⟨_, _, rfl, _⟩ | ⟨cl, msg, rv, rfl, _⟩
        all_goals
          simp [bindO, brkResult, chunkReservedError]
          exact ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hh, hJ⟩⟩
      · simp [bindO, brkResult]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨d, w, rfl, hQ⟩⟩
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨rfl, hSh, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · rcases hstop with ⟨_, _, rfl, _⟩ | ⟨cl, msg, rv, rfl, _⟩
    all_goals exact ⟨_, _, rfl, .inl ⟨rfl, hSh, by simpa using hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨_, rfl, hQ⟩⟩

/-- **`%chunk_p` の一般の仕様（予約された Symbol のキーで止まる形）**: 番地 `b` の配列 `ys` の先頭の `ks.length` 個のキーが `ChunkKey` で、
次の要素のキーが予約された Symbol `:r` なら、それまでに閉じた区切り `(chunkAccK (ks.zip ys)).2` を順にブロックに渡したあと、
`chunkReservedError` で止まる。`arr_chunk_p_errStopsG` の、`ChunkStop` が予約された Symbol の場合。 -/
theorem arr_chunk_p_errStopsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  arr_chunk_p_errStopsG hms hbW ha hj hfuel hkey (.reserved hkeyr hr) hck

/-! ## 系 -/

/-- `arr_chunk_p_yieldsF` の、キーに Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を許す形。区切りは `chunkRunsK`。
`arr_chunk_p_stopsK` の、ブロックが `break` しない場合。 -/
theorem arr_chunk_p_yieldsK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hck : ∀ v ∈ ks, ChunkKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRunsK (ks.zip ys)).length (runRF h.length (chunkRunsK (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (arr_chunk_p_stopsK hms hbW ha hlen hfuel hkey hck)

/-- `arr_chunk_p_yieldsF` の、外のブロックが `break` で抜けてよい形。`arr_chunk_p_stopsK` の、キーがすべて `PlainKey` の場合
（区切りは `chunkRuns` と同じになる）。 -/
theorem arr_chunk_p_stopsF {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) := by
  rw [← chunkRunsK_zip_of_plain (ys := ys) hplain]
  exact arr_chunk_p_stopsK hms hbW ha hlen hfuel hkey (fun v hv => (hplain v hv).norm.chunkKey)

/-- `arr_chunk_p_yieldsW` の、渡す配列が新しい番地にあること（`runRF`）まで述べる形。`arr_chunk_p_stopsF` の、ブロックが
`break` しない場合。 -/
theorem arr_chunk_p_yieldsF {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) :=
  chunkYieldsW_of_packStopsW (arr_chunk_p_stopsF hms hbW ha hlen hfuel hkey hplain)

/-- `arr_chunk_p_yieldsK` から示し直したもの。主張は `arr_chunk_p_yieldsF` と同じ（名前を残している）。 -/
theorem arr_chunk_p_yieldsF_of_K {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runRF h.length (chunkRuns (ks.zip ys))) :=
  arr_chunk_p_yieldsF hms hbW ha hlen hfuel hkey hplain

/-- 形。`arr_chunk_p_yieldsF` の系にした（主張は変えていない）。 -/
theorem arr_chunk_p_yieldsW {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  ChunkYieldsW.mono_R (fun _ _ _ h => runRF_runR h) (arr_chunk_p_yieldsF hms hbW ha hlen hfuel hkey hplain)

/-- 形（ブロックはヒープを末尾に伸ばすだけ）。`arr_chunk_p_yieldsW` の系にした。 -/
theorem arr_chunk_p_yields {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value}
    (hms : NoDef ms "Array#%chunk_p&")
    (ha : arrGet h b = some ys) (hlen : ks.length = ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ys.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]] c' s = (.ok (ks[i]'(by omega)), s))
    (hplain : ∀ v ∈ ks, PlainKey v) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkRuns (ks.zip ys)).length (runR (chunkRuns (ks.zip ys))) :=
  chunkYields_of_W (arr_chunk_p_yieldsW (W := fun _ => False) hms id ha hlen hfuel
    (fun i hi k' c' s hm hs => hkey i hi k' c' s hm (heapUpd_false_iff.1 hs)) hplain)

/-- **`%chunk_p` が予約された Symbol のキーで止まる**: `arr_chunk_p_errStopsK` の、ブロックが `break` しない場合。
番地 `b` の配列 `ys` の先頭の `ks.length` 個のキー（Proc の値）が `ChunkKey` で、次の要素のキーが予約された Symbol `:r` なら、
それまでに閉じた区切り（`(chunkAccK (ks.zip ys)).2`）を順にブロックに渡したあと、`chunkReservedError` で止まる。 -/
theorem arr_chunk_p_errK {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys ks : List Value} {r : String}
    (hms : NoDef ms "Array#%chunk_p&") (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hj : ks.length < ys.length) (hfuel : ys.length < c.fuel)
    (hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[i]'(by omega)] c' s = (.ok ks[i], s))
    (hkeyr : ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, ys[ks.length]] c' s = (.ok (.sym r), s))
    (hck : ∀ v ∈ ks, ChunkKey v) (hr : ReservedSym r) :
    ChunkErrW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" chunkPName)) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (chunkAccK (ks.zip ys)).2.length
      (runRF h.length (chunkAccK (ks.zip ys)).2) chunkReservedError :=
  chunkErrW_of_errStopsW (arr_chunk_p_errStopsK hms hbW ha hj hfuel hkey hkeyr hck hr)

end SpinelSem
