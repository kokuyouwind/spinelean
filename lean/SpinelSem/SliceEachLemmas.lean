import SpinelSem.ChunkEachLemmas
import SpinelSem.SliceModel

/-!
# 段階61: ブロックを覚える `chunk_while`・`slice_when` の Enumerator の `each`

docs/decisions/2026-12-03-slice-each.md・docs/decisions/2026-12-04-yield-protocol.md。`xs.chunk_while { |a, b| ... }`・
`xs.slice_when { |a, b| ... }`（すぐに `.to_a` をつけない形）を、`harness/ast.rb` は `xs.%chunk_while_e(proc { |a, b| ... })`・
`xs.%slice_when_e(proc { ... })` にする（段階60）。`%chunk_while_e` などは組の配列 `[xs, pr]` を作り、その `%chunk_while_y` などを
覚えた Enumerator を返す（`arr_slice_enumr`）。その Enumerator の `each { |r| ... }`（Enumerable の本体からは `%each_pack`）は組の配列の
`%chunk_while_y` を呼び、`%chunk_while_y` は `xs.%chunk_while_p(pr)` を呼ぶ。`%chunk_while_p` はとなりどうしの要素で Proc を呼びながら、
区切りが決まるたびに区切りの配列を渡す。

    Enumerator の each・%each_pack  →  組の配列 [xs, pr] の %chunk_while_y  →  配列 xs の %chunk_while_p(pr)

`chunk_while`（`inv = true`）と `slice_when`（`inv = false`）は、Proc の値の真偽を逆に読むだけなので、引数 `inv` でまとめて扱う。
区切りのモデル `sliceRuns` は `SliceModel.lean` にある。

## 証明の組み立て

`chunk`（`ChunkPLemmas.lean`・`ChunkEachLemmas.lean`）と同じ組み立て。評価器を開いて示すのは次の2つだけで、残りはその系
（段階61〜69 では形ごとに証明を書いていた。主張は変えていない）。

1. `arr_slice_p_stopsF_v`: 中心の繰り返し（`%chunk_while_p`・`%slice_when_p`）。Proc の呼び出しは状態を変えず、値の真偽が `g a x`。
   ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい（`PackStopsW`）
2. `arr_slice_y_unfold`: 組の配列の `%chunk_while_y` などを開く等式。これと `packStopsW_layer` から `arr_slice_y_stopsF_v` が出る。
   Enumerator の段は `chunk` と共通の `enumr_fwd_pack_stops`・`enumr_fwd_each_stops` から出る

| 形 | Proc の値 | ブロックの `break` | 何から従うか |
| --- | --- | --- | --- |
| `*_stopsF_v` | 真偽だけを使う | してよい | 上の 1・2 |
| `*_yieldsF_v` | 真偽だけを使う | しない | `*_stopsF_v` |
| `*_yieldsF` | true / false | しない | `*_yieldsF_v` |
| `*_yields_v`・`*_yields` | ブロックはヒープの末尾に足すだけ（渡す値は `sliceR`） | しない | 書き換えてよい番地を空にしたもの |

Enumerator の `%each_pack` には、結果の配列を先に作ってある形もある（`enumr_slice_packS_v`・`enumr_slice_packP_v` と、その系）。
-/

namespace SpinelSem

set_option linter.unusedSimpArgs false

/-! ## ブロックに渡す値 -/

/-- `i` 番目に渡す値: ヒープ `H` の配列で、中身は `i` 番目の区切り。 -/
def sliceR (runs : List (List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q, v = .ref "Array" q ∧ arrGet H q = some runs[i]

/-- 段階65: `sliceR` に、渡す配列の番地が `lo` 以降（呼び出しの中で新しく作ったもの）であることを足したもの。
`to_a`・`select` が渡された配列そのものを結果の配列に入れるとき、結果の配列の書き換えで中身が変わらないことに使う。 -/
def sliceRF (lo : Nat) (runs : List (List Value)) : Nat → Heap → Value → Prop := fun i H v =>
  ∃ hi : i < runs.length, ∃ q, v = .ref "Array" q ∧ lo ≤ q ∧ arrGet H q = some runs[i]

theorem sliceRF_sliceR {lo : Nat} {runs : List (List Value)} {i : Nat} {H : Heap} {v : Value}
    (h : sliceRF lo runs i H v) : sliceR runs i H v := by
  obtain ⟨hi, q, h1, -, h2⟩ := h
  exact ⟨hi, q, h1, h2⟩

/-! ## 中心の繰り返し（`%chunk_while_p`・`%slice_when_p`） -/

/-- Proc を受けて区切りを yield する本体の名前（`inv = true` が `chunk_while`）。 -/
def slicePName (inv : Bool) : String := if inv then chunkWhilePName else sliceWhenPName

/-- 組の配列のメソッドの名前（Enumerator が覚えるメソッド）。 -/
def sliceYName (inv : Bool) : String := if inv then chunkWhileYName else sliceWhenYName

/-- Enumerator を作るメソッドの名前。 -/
def sliceEName (inv : Bool) : String := if inv then chunkWhileEName else sliceWhenEName

theorem builtinEnumTarget_arrSliceP (inv : Bool) :
    builtinEnumTarget? (blockName (methodKey "Array" (slicePName inv))) =
      some (enumMethod "Array" (slicePName inv) [cmpA] [] (enumSliceWhenPE inv), true) := by
  cases inv <;> with_unfolding_all rfl

theorem slicePName_ne (inv : Bool) : (blockName (methodKey "Array" (slicePName inv)) = procCallName) = False :=
  eq_false (by cases inv <;> decide)

/-- `slicewhen_i` の本体の、ためている区切りの状態（変数 `%s`・`%w` と、ヒープの `L` 番地以降に置いた配列）。 -/
def SliceCur (ys : List Value) : Option (Value × List Value) → Nat → St → Prop
  | none, _, s => List.lookup enumS s.env = some .nil
  | some (w, run), L, s => w ∈ ys ∧ List.lookup enumW s.env = some w ∧
      ∃ q, List.lookup enumS s.env = some (.ref "Array" q) ∧ L ≤ q ∧ arrGet s.heap q = some run

/-- 切るかどうかの条件（`chunk_while` は Proc の値の否定）の評価。 -/
theorem slice_cond_run (inv : Bool) (call : Callee) (c : Ctx) (s : St) {gv : Bool}
    (hy : List.lookup enumY s.env = some (.bool gv)) :
    denote call (if inv then Expr.notOp (.var enumY) else .var enumY) c s =
      (.ok (.bool (if inv then !gv else gv)), s) := by
  have hy' : s.env.lookup enumY = .bool gv := Env.lookup_of_lookup hy
  cases inv <;> cases gv <;> simp [denote, rubym, var_run, hy', notM, Value.truthy, RubyM.bind_run]

/-- 切るかどうかの条件の評価（段階67、Proc の値 `v` は何でもよい）: `chunk_while` は `!v`（真偽値）、`slice_when` は `v` そのもの。 -/
theorem slice_cond_run_v (inv : Bool) (call : Callee) (c : Ctx) (s : St) {v : Value}
    (hy : List.lookup enumY s.env = some v) :
    denote call (if inv then Expr.notOp (.var enumY) else .var enumY) c s =
      (.ok (if inv then .bool (!v.truthy) else v), s) := by
  have hy' : s.env.lookup enumY = v := Env.lookup_of_lookup hy
  cases inv <;> simp [denote, rubym, var_run, hy', notM, RubyM.bind_run]

theorem lookup_restore_xyc' {E0 : Env} (hx : List.lookup "%x" E0 = none) (hy : List.lookup "%y" E0 = none)
    (hc : List.lookup "%c" E0 = none) (E : Env) (z : String) :
    List.lookup z (restoreVars E0 ["%x", "%y", "%c"] E) = if z = "%x" ∨ z = "%y" ∨ z = "%c" then none else List.lookup z E :=
  lookup_restore_xyc hx hy hc E z

/-- **`%chunk_while_p(pr)`・`%slice_when_p(pr)` の中心の繰り返し**（段階80）: 正常に終わる形（`arr_slice_p_stopsF_v`）と、Proc の例外で
止まる形（`arr_slice_p_errStopsF_v`）を、1つの証明で示す。先頭から `m` 番目の要素までは、となりどうし `ys[i-1]`・`ys[i]` で
Proc の呼び出しが状態を変えずに値を返し、その真偽が `g`（`hok`）。`m` が要素の数より小さければ、`ys[m-1]`・`ys[m]` で Proc の
呼び出しが例外 `.exc cl msg rv` で止まる（`herr`。ヒープは末尾に足すだけで、出力は変えない）。

- `m` が要素の数なら、区切り `sliceRuns` をすべて渡して正常に終わる
- そうでなければ、先頭 `m` 個で閉じた区切り `(sliceAcc cut (ys.take m)).2` を渡したあと、同じ例外で止まる

どちらでも、ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい。ブロックに渡す回数の上限 `n` は、2つの場合の
渡す数のどちらも含むようにとる（`hn1`・`hn2`）。 -/
theorem arr_slice_p_core (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool} {m n : Nat} {cl msg : String} {rv : Value}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel) (hmle : m ≤ ys.length)
    (hok : ∀ i (h0 : 0 < i) (hi : i < m) k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, ys[i - 1], ys[i]] c' s = (.ok v, s) ∧ v.truthy = g ys[i - 1] ys[i])
    (herr : ∀ (hlt : m < ys.length), 0 < m ∧ ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ s', table ms (k' + 1) procCallName [.ref "Proc" p, ys[m - 1], ys[m]] c' s = (.error (.exc cl msg rv), s') ∧
        s'.out = s.out ∧ ∃ t, s'.heap = s.heap ++ t)
    (hn1 : m = ys.length → (sliceRuns (sliceCut inv g) ys).length ≤ n)
    (hn2 : (sliceAcc (sliceCut inv g) (ys.take m)).2.length ≤ n) :
    ∀ (y : Blk) (st : St) (J : Nat → St → Prop) (Q : Error → St → Prop), HeapUpd W h st.heap →
      (∀ i s (e : Env), J i s → J i { s with env := e }) →
      (∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t }) → J 0 st →
      (∀ i (_ : i < n) s v, J i s → HeapUpd W h s.heap → sliceRF h.length (sliceRuns (sliceCut inv g) ys) i s.heap v →
        (∃ v' s', y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (i + 1) s') ∨
        (∃ d w s', y [v] s = (.error (.brkOut d w), s') ∧ d < st.frames.length ∧ Q (.brkOut d w) s')) →
      ∃ r s', table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
          { c with blk := some y } st = (r, s') ∧
        ((m = ys.length ∧ ∃ v', r = .ok v' ∧ s'.env = st.env ∧ HeapUpd W h s'.heap ∧
            J (sliceRuns (sliceCut inv g) ys).length s') ∨
          (m < ys.length ∧ r = .error (.exc cl msg rv) ∧ HeapUpd W h s'.heap ∧
            ∃ (e : Env) (F : List Env), J (sliceAcc (sliceCut inv g) (ys.take m)).2.length { s' with env := e, frames := F }) ∨
          (∃ e, r = .error e ∧ Q e s')) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨h1, h2, h3⟩ := hms
  have hcp : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY).hasProcRet = false := by cases inv <;> rfl
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, invokeDefO, h1, h2, h3, slicePName_ne, builtinEnumTarget_arrSliceP, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumSliceWhenPE, enumSeqs, enumEachE,
    defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumProcCallE, enumPushE, hcp]
  have hCrun := slice_cond_run_v inv
  generalize hC : (if inv = true then (Expr.var enumY).notOp else Expr.var enumY) = C at hCrun
  generalize hB : Expr.seq _ _ = B
  let cut := sliceCut inv g
  let runs := sliceRuns cut ys
  let accm := (sliceAcc cut (ys.take m)).2
  have key : ∃ r S, denote (table ms (k+1)) B { c with blk := some y }
      { env := [(blockMarker, Value.bool true), (selfKey, Value.ref "Array" b), (cmpA, Value.ref "Proc" p)],
        out := st.out, heap := st.heap, frames := st.frames } = (r, S) ∧
      ((m = ys.length ∧ r = .ok .nil ∧ HeapUpd W h S.heap ∧ J runs.length S) ∨
        (m < ys.length ∧ r = .error (.exc cl msg rv) ∧ HeapUpd W h S.heap ∧
          ∃ (e : Env) (F : List Env), J accm.length { S with env := e, frames := F }) ∨
        (∃ d w, r = .error (.brkOut d w) ∧ Q (.brkOut d w) S)) := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumS, enumW,
      denoteArgs_nil, blockMarker]
    rw [sendBlock_array]
    generalize hBK : blockM [enumX] [enumX, enumY, cmpVar] _ = BK
    let I : Nat → St → Prop := fun i s => i ≤ m ∧ arrGet s.heap b = some ys ∧
      List.lookup selfKey s.env = some (.ref "Array" b) ∧ List.lookup cmpA s.env = some (.ref "Proc" p) ∧
      List.lookup blockMarker s.env = some (.bool true) ∧
      List.lookup enumX s.env = none ∧ List.lookup enumY s.env = none ∧ List.lookup cmpVar s.env = none ∧
      ∃ H0 t, s.heap = H0 ++ t ∧ HeapUpd W h H0 ∧ J (sliceAcc cut (ys.take i)).2.length { s with heap := H0 } ∧
        SliceCur ys (sliceAcc cut (ys.take i)).1 H0.length s
    let Q' : Error → St → Prop := fun e s =>
      (e = .exc cl msg rv ∧ m < ys.length ∧ HeapUpd W h s.heap ∧
        ∃ (e : Env) (F : List Env), J accm.length { s with env := e, frames := F }) ∨
      ((∃ d w, e = .brkOut d w) ∧ Q e s)
    have hstep : ∀ i (hi : i < ys.length) s, I i s →
        (∃ v s', BK.run [ys[i]] { c with blk := some y } s = (.ok v, s') ∧ I (i + 1) s') ∨
        (∃ e s', BK.run [ys[i]] { c with blk := some y } s = (.error e, s') ∧ Q' e s') := by
      intro i hi s ⟨him, hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩
      subst hBK
      have hxi : ys[i] ∈ ys := List.getElem_mem hi
      have hext : HeapUpd W h s.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
      simp only [enumX, enumY, cmpVar] at hx hyv hcv
      have hsucc := sliceAcc_take_succ cut ys i hi
      have hcurfst : i = 0 ∨ 0 < i ∧ ∃ run', (sliceAcc cut (ys.take i)).1 = some (ys[i - 1], run') := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · exact .inl h0
        · right
          refine ⟨h0, ?_⟩
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simpa using sliceAcc_take_cur cut ys j (by omega)
      have hmono : i + 1 ≤ m → ∃ more, accm = (sliceAcc cut (ys.take (i + 1))).2 ++ more :=
        fun hle => sliceAcc_take_acc_mono cut ys hle
      generalize hcs : sliceAcc cut (ys.take i) = cs at hJs hcur hsucc hcurfst
      obtain ⟨cur, acc⟩ := cs
      cases cur with
      | none =>
        left
        have hi0 : i = 0 := by
          rcases hcurfst with h0 | ⟨_, _, h0⟩
          · exact h0
          · simp at h0
        have him' : i < m := by
          rcases Nat.lt_or_ge i m with h0 | h0
          · exact h0
          · have := (herr (by omega)).1; omega
        have hs0 : s.env.lookup "%s" = .nil := Env.lookup_of_lookup hcur
        simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
          Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, arrLit, allocO, isAVH_nil_nil]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        simp only [sliceStep] at hsucc
        have hL : H0.length ≤ s.heap.length := by rw [hH]; simp
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t ++ [.arr [ys[i]]], by simp [hH], hH0, ?_, ?_⟩
        · exact arrGet_append_list hb _
        all_goals try simp only [lookup_restore_xyc hx hyv hcv]
        · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
        · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
        · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
        · simp [enumX]
        · simp [enumY]
        · simp [cmpVar]
        · rw [hsucc]; exact hJe _ _ _ hJs
        · rw [hsucc]
          simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
          refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s.heap.length, by simp [lookup_set_ne, lookup_set_self, enumS], hL, ?_⟩
          simp [arrGet]
      | some wr =>
        obtain ⟨wk, run⟩ := wr
        obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
        have hi0 : 0 < i := by
          rcases hcurfst with h0 | ⟨h0, _⟩
          · subst h0; simp [sliceAcc] at hcs
          · exact h0
        have hwk' : wk = ys[i - 1] := by
          rcases hcurfst with h0 | ⟨_, _, h0⟩
          · omega
          · simp at h0; exact h0.1
        subst hwk'
        have hs0 : s.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
        have hw0 : s.env.lookup "%w" = ys[i - 1] := Env.lookup_of_lookup hw
        have hbl : b < h.length := arrGet_lt ha
        have hH0l : h.length ≤ H0.length := hH0.1
        have hbq : b ≠ q := by omega
        have hql : q < s.heap.length := arrGet_lt hqa
        by_cases hlt : i < m
        · obtain ⟨v, hv, hvt⟩ := hok i hi0 hlt k { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } rfl hext
          have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i - 1], ys[i]]
              { mode := c.mode, fuel := c.fuel, blk := some y }
              { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
              (.ok v, { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames }) := by
            simp only [cmpA] at ha'
            rw [Env.lookup_of_lookup ha', dispatch_proc]
            exact hv
          have hC2 := hCrun (table ms (k + 1)) { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := (s.env.set "%x" ys[i]).set "%y" v, out := s.out, heap := s.heap, frames := s.frames }
            (v := v) (by simp [lookup_set_self, enumY])
          have hvt' : (if inv then Value.bool (!v.truthy) else v).truthy = cut ys[i - 1] ys[i] := by
            show _ = sliceCut inv g ys[i - 1] ys[i]
            rw [sliceCut, ← hvt]
            cases inv
            · rfl
            · generalize v.truthy = tv; cases tv <;> rfl
          generalize (if inv then Value.bool (!v.truthy) else v) = r at hC2 hvt'
          simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
            Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, hw0, isAVH_arr_nil, hdisp, hC2]
          simp only [sliceStep] at hsucc
          by_cases hk : cut ys[i - 1] ys[i] = true
          · simp only [hvt', hk, ↓reduceIte]
            simp only [hk, ite_true] at hsucc
            have hm2 : List.lookup blockMarker ((s.env.set "%x" ys[i]).set "%y" v) = some (.bool true) := by
              simpa [lookup_set_ne, blockMarker] using hm
            obtain ⟨rest, hrest⟩ := sliceAcc_take_prefix cut ys (i + 1)
            rw [hsucc] at hrest
            have hltr : acc.length < runs.length := by simp only [runs]; rw [hrest]; simp
            have hltn : acc.length < n := by
              obtain ⟨more, hmore⟩ := hmono (by omega)
              rw [hsucc] at hmore
              have : accm.length = acc.length + 1 + more.length := by rw [hmore]; simp; omega
              have hn2' : accm.length ≤ n := hn2
              omega
            have hget : runs[acc.length] = run := by
              have : ∀ (L : List (List Value)) (hL : L = acc ++ [run] ++ rest) (h' : acc.length < L.length),
                  L[acc.length] = run := by intro L hL h'; subst hL; simp
              exact this runs hrest hltr
            have hJ2 : J acc.length (St.mk ((s.env.set "%x" ys[i]).set "%y" v) s.out s.heap s.frames) := by
              have := hJh _ _ t hJs
              have := hJe _ _ ((s.env.set "%x" ys[i]).set "%y" v) this
              simpa [hH] using this
            have hR : sliceRF h.length runs acc.length s.heap (.ref "Array" q) := ⟨hltr, q, rfl, by omega, by rw [hget]; exact hqa⟩
            rcases hy acc.length hltn _ _ hJ2 hext hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
            rotate_left
            · right
              simp only [yieldM, yieldO, hm2, hy3]
              simp [bindO]
              exact ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨⟨d3, w3, rfl⟩, hQ3⟩⟩
            left
            simp only [yieldM, yieldO, hm2, hy3]
            simp [bindO, he3, Env.lookup_set_of_ne, Env.lookup_set_self, arrLit, allocO]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s3.heap, [.arr [ys[i]]], rfl,
              hext.trans hu3, ?_, ?_⟩
            · simp only; exact arrGet_append_list (hu3.arrGet hbW hb) _
            all_goals try simp only [lookup_restore_xyc hx hyv hcv, he3]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; simpa using hJe _ _ _ hJ3
            · rw [hsucc]
              simp only [SliceCur, lookup_restore_xyc hx hyv hcv, he3]
              refine ⟨hxi, by simp [lookup_set_ne, lookup_set_self, enumW], s3.heap.length,
                by simp [lookup_set_ne, lookup_set_self, enumS], Nat.le_refl _, ?_⟩
              simp [arrGet]
          · left
            simp only [hvt', hk, ↓reduceIte]
            simp only [hk] at hsucc
            have hpush : ∀ E : Env, arraySendO c.mode q "<<" [ys[i]] { env := E, out := s.out, heap := s.heap, frames := s.frames } =
                (.ok (.ref "Array" q), { env := E, out := s.out, heap := s.heap.set q (.arr (run ++ [ys[i]])), frames := s.frames }) := by
              intro E; simp [arraySendO, hqa, St.setHeap]
            simp [Env.lookup_set_of_ne, Env.lookup_set_self, dispatch_array, hpush]
            refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            obtain ⟨t', ht'⟩ := set_append_ext (t := t) hq (.arr (run ++ [ys[i]]))
            refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H0, t', by rw [hH, ht'], hH0, ?_, ?_⟩
            · simp only; rw [arrGet_set_ne hbq.symm]; exact hb
            all_goals try simp only [lookup_restore_xyc hx hyv hcv]
            · simp [lookup_set_ne, selfKey] at hself ⊢; exact hself
            · simp [lookup_set_ne, cmpA] at ha' ⊢; exact ha'
            · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
            · simp [enumX]
            · simp [enumY]
            · simp [cmpVar]
            · rw [hsucc]; exact hJe _ _ _ hJs
            · rw [hsucc]
              simp only [SliceCur, lookup_restore_xyc hx hyv hcv]
              refine ⟨hxi, by simp [lookup_restore_xyc hx hyv hcv, lookup_set_ne, lookup_set_self, enumW], q,
                by simpa [lookup_restore_xyc hx hyv hcv, lookup_set_ne, enumS] using hsq, hq, ?_⟩
              exact arrGet_set_self hql _
        · right
          have him2 : i = m := by omega
          have hml : m < ys.length := by omega
          obtain ⟨-, herr'⟩ := herr hml
          subst him2
          obtain ⟨s2, hv, hout, t2, hheap⟩ := herr' k { mode := c.mode, fuel := c.fuel, blk := some y }
            { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } rfl hext
          have hdisp : dispatch (table ms (k + 1)) (s.env.lookup "%a") "call" [ys[i - 1], ys[i]]
              { mode := c.mode, fuel := c.fuel, blk := some y }
              { env := s.env.set "%x" ys[i], out := s.out, heap := s.heap, frames := s.frames } =
              (.error (.exc cl msg rv), s2) := by
            simp only [cmpA] at ha'
            rw [Env.lookup_of_lookup ha', dispatch_proc]
            exact hv
          simp [Block.run, blockM, blockO, bindParams, rubym, enumX, enumY, cmpVar, denoteArgs_cons, denoteArgs_nil, denote,
            Env.lookup_set_self, var, Env.lookup_set_of_ne, hs0, hw0, isAVH_arr_nil, hdisp]
          refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨rfl, hml, ?_, s.env, s.frames, ?_⟩⟩
          · simp only [hheap]; exact hext.trans (HeapUpd.append _ _ _)
          · have := hJh _ _ (t ++ t2) hJs
            obtain ⟨e2, o2, hp2, f2⟩ := s2
            simp only at hout hheap
            subst hout hheap
            simp only [accm, hcs]
            simpa [hH] using this
    have h0 : I 0 { env := [("%s", Value.nil), ("%block", Value.bool true), ("self", Value.ref "Array" b),
        ("%a", Value.ref "Proc" p)], out := st.out, heap := st.heap, frames := st.frames } := by
      refine ⟨Nat.zero_le _, hst.arrGet hbW ha, rfl, rfl, rfl, rfl, rfl, rfl, st.heap, [], by simp,
        hst, ?_, rfl⟩
      simpa [sliceAcc] using hJe _ _ _ hJ0
    rcases each_arr_stops (mode := c.mode) I Q' (fun i s hI => hI.2.1) hstep hfuel h0
      with ⟨s', hloop, hI⟩ | ⟨e, s', hloop, hQ'⟩
    rotate_left
    · simp only [Block.run] at hloop ⊢
      rw [hloop]
      rcases hQ' with ⟨rfl, hml, hu, e, F, hJ⟩ | ⟨⟨d, w, rfl⟩, hQ⟩
      · simp [bindO, brkResult]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr (.inl ⟨hml, rfl, hu, e, F, hJ⟩)⟩
      · simp [bindO, brkResult]
        exact ⟨_, _, ⟨rfl, rfl⟩, .inr (.inr ⟨d, w, rfl, hQ⟩)⟩
    simp only [Block.run] at hloop ⊢
    rw [hloop]
    simp only [bindO]
    obtain ⟨hmle', hb, hself, ha', hm, hx, hyv, hcv, H0, t, hH, hH0, hJs, hcur⟩ := hI
    have hmeq : m = ys.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hJs hcur
    generalize hcs : sliceAcc cut ys = cs at hJs hcur
    have hruns : runs = cs.2 ++ (cs.1.map Prod.snd).toList := by simp [runs, sliceRuns, ← hcs, cut]
    obtain ⟨cur, acc⟩ := cs
    have hext : HeapUpd W h s'.heap := by rw [hH]; exact hH0.trans (HeapUpd.append _ _ _)
    cases cur with
    | none =>
      have hs0 : List.lookup "%s" s'.env = some .nil := hcur
      simp [hs0, isAVH_nil_nil, bindO]
      refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨hmeq, rfl, hext, ?_⟩⟩
      have := hJh _ _ t hJs
      show J runs.length s'
      rw [hruns]
      simpa [← hH] using this
    | some wr =>
      obtain ⟨wk, run⟩ := wr
      obtain ⟨hwk, hw, q, hsq, hq, hqa⟩ := hcur
      simp only [enumS, enumW] at hsq hw
      simp [hsq, isAVH_arr_nil, bindO, denoteArgs_cons, denoteArgs_nil, denote, rubym, var]
      have hruns' : runs = acc ++ [run] := by simpa using hruns
      have hlt : acc.length < runs.length := by rw [hruns']; simp
      have hltn : acc.length < n := Nat.lt_of_lt_of_le hlt (hn1 hmeq)
      have hget : runs[acc.length] = run := by
        have : ∀ (L : List (List Value)) (hL : L = acc ++ [run]) (h' : acc.length < L.length),
            L[acc.length] = run := by intro L hL h'; subst hL; simp
        exact this runs hruns' hlt
      have hJ2 : J acc.length s' := by
        have := hJh _ _ t hJs
        rw [← hH] at this; exact this
      have hR : sliceRF h.length runs acc.length s'.heap (.ref "Array" q) :=
        ⟨hlt, q, rfl, by have := hH0.1; omega, by rw [hget]; exact hqa⟩
      have hs0 : s'.env.lookup "%s" = .ref "Array" q := Env.lookup_of_lookup hsq
      rw [hs0]
      rcases hy acc.length hltn _ _ hJ2 hext hR with ⟨v3, s3, hy3, he3, hu3, hJ3⟩ | ⟨d3, w3, s3, hy3, -, hQ3⟩
      rotate_left
      · simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
        exact ⟨_, _, rfl, .inr (.inr ⟨d3, w3, rfl, hQ3⟩)⟩
      simp only [Functor.map, RubyM.bind, yieldM, yieldO, hm, hy3, bindO, Function.comp, RubyM.pure]
      refine ⟨_, _, rfl, .inl ⟨hmeq, rfl, hext.trans hu3, ?_⟩⟩
      show J runs.length s3
      rw [hruns']; simpa using hJ3
  obtain ⟨r, S, hS, hcase⟩ := key
  rw [hS]
  rcases hcase with ⟨hmeq, rfl, hSh, hSJ⟩ | ⟨hml, rfl, hSh, e, F, hSJ⟩ | ⟨d, w, rfl, hQ⟩
  · exact ⟨_, _, rfl, .inl ⟨hmeq, ⟨_, rfl⟩, rfl, hSh, by simpa using hJe _ _ st.env hSJ⟩⟩
  · exact ⟨_, _, rfl, .inr (.inl ⟨hml, rfl, hSh, e, F, hSJ⟩)⟩
  · exact ⟨_, _, rfl, .inr (.inr ⟨_, rfl, hQ⟩)⟩

/-- **`%chunk_while_p(pr)`・`%slice_when_p(pr)` の一般の仕様**（段階69 の形）: 番地 `b` の配列 `ys` について、Proc `pr` の呼び出しが
状態を変えず、値の真偽（`v.truthy`）が `g a x` なら、`sliceCut inv g` で切った区切りの配列を順にブロックに渡す。渡す配列は呼び出しの
中で作った新しいもの（番地は `h.length` 以降、`sliceRF`）。ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい（`PackStopsW`）。

段階80 から、Proc が例外で止まる形とあわせて示した `arr_slice_p_core` の系（主張は変えていない）。 -/
theorem arr_slice_p_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) := by
  intro y st J Q hst hJe hJh hJ0 hy
  obtain ⟨r, s', hr, hcase⟩ := arr_slice_p_core inv (m := ys.length) (n := (sliceRuns (sliceCut inv g) ys).length)
    (cl := "") (msg := "") (rv := .nil) (k := k) hms hbW ha hfuel (Nat.le_refl _)
    (fun i _ _ k' c' s hm hu => hcall _ (List.getElem_mem _) _ (List.getElem_mem _) k' c' s hm hu)
    (fun hlt => absurd hlt (Nat.lt_irrefl _)) (fun _ => Nat.le_refl _)
    (by rw [List.take_of_length_le (Nat.le_refl _)]; simp [sliceRuns]) y st J Q hst hJe hJh hJ0 hy
  refine ⟨r, s', hr, ?_⟩
  rcases hcase with ⟨_, v', hv, he, hu, hJ⟩ | ⟨hlt, -⟩ | hq
  · exact .inl ⟨v', hv, he, hu, hJ⟩
  · exact absurd hlt (Nat.lt_irrefl _)
  · exact .inr hq

/-- `arr_slice_p_yieldsF` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`arr_slice_p_stopsF_v` の、ブロックが `break` しない場合。 -/
theorem arr_slice_p_yieldsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  chunkYieldsW_of_packStopsW (arr_slice_p_stopsF_v inv hms hbW ha hfuel hcall)

/-- **`%chunk_while_p(pr)`・`%slice_when_p(pr)` は区切りを順に渡す**（段階65 の形。書き換えてよい番地 `W` つき）: 番地 `b` の
配列 `ys` について、Proc `pr` の呼び出しが状態を変えずに `ys` の要素どうしで true / false（`g a x`）を返すなら、`sliceCut inv g` で
切った区切りの配列を順にブロックに渡す。渡す配列は呼び出しの中で作った新しいもの（番地は `h.length` 以降、`sliceRF`）。 段階67 で `arr_slice_p_yieldsF_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_p_yieldsF (inv : Bool) {W : Nat → Prop} {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hbW : ¬ W b)
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW W (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_p_yieldsF_v (inv := inv) (W := W) (ms := ms) (k := k) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (hbW := hbW) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `arr_slice_p_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem arr_slice_p_yields_v (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => sliceRF_sliceR h)
    (arr_slice_p_yieldsF_v inv (W := fun _ => False) hms id ha hfuel
      (fun a ha x hx k' c' s hm hs => hcall a ha x hx k' c' s hm (heapUpd_false_iff.1 hs))))

/-- 段階61 の形（ブロックはヒープを末尾に伸ばすだけ、`sliceR`）。段階65 で `arr_slice_p_yieldsF` の系にした（主張は変えていない）。 段階67 で `arr_slice_p_yields_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_p_yields (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 2) (blockName (methodKey "Array" (slicePName inv))) [.ref "Array" b, .ref "Proc" p]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_p_yields_v (inv := inv) (ms := ms) (k := k) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms := hms) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## 組の配列の `%chunk_while_y`・`%slice_when_y` -/

theorem builtinEnumTarget_arrSliceY (inv : Bool) :
    builtinEnumTarget? (blockName (methodKey "Array" (sliceYName inv))) =
      some (enumMethod "Array" (sliceYName inv) [] [] (enumChunkFwdE (slicePName inv)), true) := by
  cases inv <;> with_unfolding_all rfl

theorem sliceYName_ne (inv : Bool) : (blockName (methodKey "Array" (sliceYName inv)) = procCallName) = False :=
  eq_false (by cases inv <;> decide)

/-- 組の配列 `[xs, pr]`（番地 `w`）の `%chunk_while_y`・`%slice_when_y` は、受けた値をそのまま `yield` するブロックをつけて
`xs.%chunk_while_p(pr)`・`xs.%slice_when_p(pr)` を呼ぶ。 -/
theorem arr_slice_y_unfold (inv : Bool) {ms : Methods} {k w b p : Nat} {c : Ctx} {Y : Blk} {st : St}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hw : arrGet st.heap w = some [.ref "Array" b, .ref "Proc" p]) :
    table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 2) (blockName (methodKey "Array" (slicePName inv)))
        [.ref "Array" b, .ref "Proc" p] { c with blk := some (fwdBlk (table ms (k + 2)) c [enumX] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Array" w)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms1
  rw [table_succ]
  simp only [Methods.find?] at h1
  simp [invokeO, invokeDefO, h1, h2, h3, sliceYName_ne, builtinEnumTarget_arrSliceY, invokeBuiltinO, invokeBlockO, Methods.find?]
  simp [enumMethod, withHomeO, catchRetO, enumChunkFwdE, Expr.hasProcRet, Expr.hasProcRetList]
  simp [denote, rubym, selfVal, evalSelf, liftE, List.lookup, Env.lookup, selfKey, denoteArgs_cons, denoteArgs_nil,
    dispatch_array, arraySendO, hw, arrIndex, blockMarker, normIndex]
  have hf : enumFallback "Array" (slicePName inv) true = true := by cases inv <;> decide
  rw [sendBlock_array_enum _ _ hf]
  rfl

/-- **組の配列 `[xs, pr]`（番地 `w`）の `%chunk_while_y`・`%slice_when_y` の一般の仕様**（段階69 の形）: `arr_slice_p_stopsF_v` と同じことが
成り立つ。`xs` の区切りの配列を順にブロックに渡す。ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい。 -/
theorem arr_slice_y_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  packStopsW_layer (ls := [enumX]) (table ms (k + 2)) c (fun E v hx _ => restore_x_set hx v)
    (arr_slice_p_stopsF_v inv (k := k) hms2 hbW ha hfuel hcall)
    (fun Y st hst => arr_slice_y_unfold inv hms1 (hst.arrGet hwW hw)) ⟨rfl, rfl, by simp [enumX]⟩

/-- `arr_slice_y_yieldsF` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`arr_slice_y_stopsF_v` の、ブロックが `break` しない場合。 -/
theorem arr_slice_y_yieldsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  chunkYieldsW_of_packStopsW (arr_slice_y_stopsF_v inv hms1 hms2 hwW hbW hw ha hfuel hcall)

/-- 組の配列 `[xs, pr]` の `%chunk_while_y`・`%slice_when_y`（書き換えてよい番地つき）。 段階67 で `arr_slice_y_yieldsF_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_y_yieldsF (inv : Bool) {W : Nat → Prop} {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv)))) (hwW : ¬ W w) (hbW : ¬ W b)
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW W (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_y_yieldsF_v (inv := inv) (W := W) (ms := ms) (k := k) (w := w) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms1 := hms1) (hms2 := hms2) (hwW := hwW) (hbW := hbW) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `arr_slice_y_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`arr_slice_y_yieldsF_v` の、書き換えてよい番地がない場合。 -/
theorem arr_slice_y_yields_v (inv : Bool) {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => sliceRF_sliceR h)
    (arr_slice_y_yieldsF_v inv (W := fun _ => False) hms1 hms2 id id hw ha hfuel
      (fun a ha x hx k' c' s hm hs => hcall a ha x hx k' c' s hm (heapUpd_false_iff.1 hs))))

/-- 組の配列 `[xs, pr]` の `%chunk_while_y`・`%slice_when_y`（`Enumerator#each` が呼ぶ）も、`xs` の区切りを順にブロックに渡す。 段階67 で `arr_slice_y_yields_v` の系にした（主張は変えていない）。 -/
theorem arr_slice_y_yields (inv : Bool) {ms : Methods} {k w b p : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    {g : Value → Value → Bool}
    (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 3) (blockName (methodKey "Array" (sliceYName inv))) [.ref "Array" w]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  arr_slice_y_yields_v (inv := inv) (ms := ms) (k := k) (w := w) (b := b) (p := p) (c := c) (h := h) (ys := ys) (g := g) (hms1 := hms1) (hms2 := hms2) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## Enumerator の `%each_pack` -/

/-- 組の配列の `%chunk_while_y`・`%slice_when_y` は、ブロックを覚える Enumerator が覚えるメソッド。 -/
theorem fwdMeth_slice (inv : Bool) : FwdMeth (sliceYName inv) := by
  cases inv <;> simp [FwdMeth, sliceYName, sliceWhenYName, chunkWhileYName]

/-- **`chunk_while`・`slice_when` の Enumerator の `%each_pack` の一般の仕様**（Enumerable の本体が呼ぶ `each`。段階69 の形）: 番地 `a` の
Enumerator が組の配列 `[xs, pr]`（番地 `w`）の `%chunk_while_y`・`%slice_when_y` を覚えていれば、`arr_slice_p_stopsF_v` と同じことが
成り立つ。`xs` の区切りの配列を順にブロックに渡す。ブロックは番地 `W` を書き換えてよく、`break` で抜けてもよい。 -/
theorem enumr_slice_pack_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  enumr_fwd_pack_stops (fwdMeth_slice inv) hms0 haW hf hrecv hmeth
    (arr_slice_y_stopsF_v inv hms1 hms2 hwW hbW hw ha hfuel hcall)

/-- `enumr_slice_pack_yieldsF` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`enumr_slice_pack_stopsF_v` の、ブロックが `break` しない場合。 -/
theorem enumr_slice_pack_yieldsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  chunkYieldsW_of_packStopsW (enumr_slice_pack_stopsF_v inv hms0 hms1 hms2 haW hwW hbW hf hrecv hmeth hw ha hfuel hcall)

/-- **`chunk_while`・`slice_when` の Enumerator の `%each_pack`**（Enumerable の本体が呼ぶ `each`。書き換えてよい番地つき）:
番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の `%chunk_while_y`・`%slice_when_y` を覚えていれば、`xs` の区切りの配列を
順にブロックに渡す。 段階67 で `enumr_slice_pack_yieldsF_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_pack_yieldsF (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  enumr_slice_pack_yieldsF_v (inv := inv) (W := W) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (haW := haW) (hwW := hwW) (hbW := hbW) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ### 結果の配列を先に作ってある形

`to_a`・`select`・`map`・`take_while` などの本体は結果の配列（番地 `h.length`）を、`partition` は結果の配列を 2 つ作ってから
`%each_pack` を呼ぶ。その形に合わせて、上の定理のヒープと書き換えてよい番地を具体的にしたもの。 -/

/-- `enumr_slice_packF` の、外のブロックが `break` で抜けてよい形（段階69）。 -/
theorem enumr_slice_packS_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (h ++ [.arr []]) (sliceRuns (sliceCut inv g) ys).length
      (sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys)) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_slice_pack_stopsF_v inv (W := (· = h.length)) (k := k) (c := c) hms0 hms1 hms2
    (by omega) (by omega) (by omega) (fieldsGet_append_list hf [HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hfuel
    (fun a ha x hx k' c' s hm hu => hcall a ha x hx k' c' s hm (heapUpd_alloc_mono hu))
  simpa using this

/-- `enumr_slice_packF` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`enumr_slice_packS_v` の、ブロックが `break` しない場合。 -/
theorem enumr_slice_packF_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (sliceRuns (sliceCut inv g) ys).length
      (sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys)) :=
  chunkYieldsW_of_packStopsW (enumr_slice_packS_v inv hms0 hms1 hms2 hf hrecv hmeth hw ha hfuel hcall)

/-- 共通の前提をまとめた形: `chunk_while`・`slice_when` の Enumerator の `%each_pack` は、結果の配列（番地 `h.length`）を
書き換えてよい形で、新しい番地（`h.length + 1` 以降）にある区切りの配列を順に渡す。 段階67 で `enumr_slice_packF_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_packF (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW (· = h.length) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr []]) (sliceRuns (sliceCut inv g) ys).length
      (sliceRF (h.length + 1) (sliceRuns (sliceCut inv g) ys)) :=
  enumr_slice_packF_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-- `enumr_slice_packP` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。 -/
theorem enumr_slice_packP_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYieldsW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []])
      (sliceRuns (sliceCut inv g) ys).length (sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys)) := by
  have hal : a < h.length := fieldsGet_lt hf
  have hwl : w < h.length := arrGet_lt hw
  have hbl : b < h.length := arrGet_lt ha
  have := enumr_slice_pack_yieldsF_v inv (W := PartW h) (k := k) (c := c) hms0 hms1 hms2
    (by simp [PartW]; omega) (by simp [PartW]; omega) (by simp [PartW]; omega)
    (fieldsGet_append_list hf [HeapObj.arr [], HeapObj.arr []]) hrecv hmeth (arrGet_append_list hw _)
    (arrGet_append_list ha _) hfuel
    (fun a ha x hx k' c' s hm hu => hcall a ha x hx k' c' s hm (heapUpd_part_mono hu))
  simpa [Nat.add_assoc] using this

/-- `chunk_while`・`slice_when` の Enumerator の `%each_pack` は、`partition` の2つの結果の配列を書き換えてよい形で、新しい番地
（`h.length + 2` 以降）にある区切りの配列を順に渡す。 段階67 で `enumr_slice_packP_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_packP (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx} {h : Heap}
    {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode →
      HeapUpd (fun j => h.length ≤ j) h s.heap →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYieldsW (PartW h) (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack")
      [.ref "Enumerator" a] { c with blk := some y } s) (fun _ => True) (h ++ [.arr [], .arr []])
      (sliceRuns (sliceCut inv g) ys).length (sliceRF (h.length + 2) (sliceRuns (sliceCut inv g) ys)) :=
  enumr_slice_packP_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## Enumerator の `each` -/

/-- **`chunk_while`・`slice_when` の Enumerator の `each` の一般の仕様**: `enumr_slice_pack_stopsF_v` の `each` 版。番地 `a` の Enumerator が
組の配列 `[xs, pr]`（番地 `w`）の `%chunk_while_y`・`%slice_when_y` を覚えていれば、`xs` の区切りの配列を順にブロックに渡す。ブロックは
番地 `W` を書き換えてよく、`break` で抜けてもよい。 -/
theorem enumr_slice_each_stopsF_v (inv : Bool) {W : Nat → Prop} {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)}
    {c : Ctx} {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (haW : ¬ W a) (hwW : ¬ W w) (hbW : ¬ W b)
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → HeapUpd W h s.heap →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) h (sliceRuns (sliceCut inv g) ys).length
      (sliceRF h.length (sliceRuns (sliceCut inv g) ys)) :=
  enumr_fwd_each_stops (fwdMeth_slice inv) hms0 haW hf hrecv hmeth
    (arr_slice_y_stopsF_v inv hms1 hms2 hwW hbW hw ha hfuel hcall)

/-- `enumr_slice_each_yields` の、Proc が真偽値以外も返してよい形（段階67）: 呼び出しの値 `v` は何でもよく、その真偽（`v.truthy`）が `g a x` であればよい。
`enumr_slice_each_stopsF_v` の、ブロックが `break` せず、ヒープの末尾に足すだけの場合。 -/
theorem enumr_slice_each_yields_v (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      ∃ v, table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok v, s) ∧ v.truthy = g a x) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  chunkYields_of_W (ChunkYieldsW.mono_R (fun _ _ _ h => sliceRF_sliceR h) (chunkYieldsW_of_packStopsW
    (enumr_slice_each_stopsF_v inv (W := fun _ => False) hms0 hms1 hms2 id id id hf hrecv hmeth hw ha hfuel
      (fun a ha x hx k' c' s hm hs => hcall a ha x hx k' c' s hm (heapUpd_false_iff.1 hs)))))

/-- **`chunk_while`・`slice_when` の Enumerator の `each`**: 番地 `a` の Enumerator が組の配列 `[xs, pr]`（番地 `w`）の
`%chunk_while_y`（`inv = true`）・`%slice_when_y`（`inv = false`）を覚えていれば、`xs` の区切りの配列を順にブロックに渡す。 段階67 で `enumr_slice_each_yields_v` の系にした（主張は変えていない）。 -/
theorem enumr_slice_each_yields (inv : Bool) {ms : Methods} {k a w b p : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value} {g : Value → Value → Bool}
    (hms0 : NoDef ms "Enumerator#each&") (hms1 : NoDef ms (blockName (methodKey "Array" (sliceYName inv))))
    (hms2 : NoDef ms (blockName (methodKey "Array" (slicePName inv))))
    (hf : fieldsGet h a = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Array" w)
    (hmeth : Env.lookup fs enumrMeth = .sym (sliceYName inv))
    (hw : arrGet h w = some [.ref "Array" b, .ref "Proc" p])
    (ha : arrGet h b = some ys) (hfuel : ys.length < c.fuel)
    (hcall : ∀ a, a ∈ ys → ∀ x, x ∈ ys → ∀ k' (c' : Ctx) (s : St), c'.mode = c.mode → (∃ t, s.heap = h ++ t) →
      table ms (k' + 1) procCallName [.ref "Proc" p, a, x] c' s = (.ok (.bool (g a x)), s)) :
    ChunkYields (fun y s => table ms (k + 4) (blockName "Enumerator#each") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun _ => True) h (sliceRuns (sliceCut inv g) ys).length
      (sliceR (sliceRuns (sliceCut inv g) ys)) :=
  enumr_slice_each_yields_v (inv := inv) (ms := ms) (k := k) (a := a) (w := w) (b := b) (p := p) (fs := fs) (c := c) (h := h) (ys := ys) (g := g) (hms0 := hms0) (hms1 := hms1) (hms2 := hms2) (hf := hf) (hrecv := hrecv) (hmeth := hmeth) (hw := hw) (ha := ha) (hfuel := hfuel) (hcall := fun a ha x hx k' c' s hm hs => ⟨_, hcall a ha x hx k' c' s hm hs, by cases g a x <;> rfl⟩)

/-! ## Enumerator を作る `%chunk_while_e`・`%slice_when_e` -/

theorem builtinEnumTarget_arrSliceE (inv : Bool) :
    builtinEnumTarget? (methodKey "Array" (sliceEName inv)) =
      some (enumMethod "Array" (sliceEName inv) [cmpA] [] (enumChunkEnumrE (sliceYName inv)), false) := by
  cases inv <;> with_unfolding_all rfl

/-- **`xs.chunk_while { ... }`・`xs.slice_when { ... }`**（`%chunk_while_e(pr)`・`%slice_when_e(pr)`）は、ヒープの末尾に
組の配列 `[xs, pr]` と、その `%chunk_while_y`・`%slice_when_y` を覚えた Enumerator を作る。 -/
theorem arr_slice_enumr (inv : Bool) {ms : Methods} {k b p : Nat} {c : Ctx} {st : St} (hms : EnumrFree ms)
    (hr : NoDef ms (methodKey "Array" (sliceEName inv))) :
    ∃ fs, dispatch (table ms (k + 2)) (.ref "Array" b) (sliceEName inv) [.ref "Proc" p] c st =
      (.ok (.ref "Enumerator" (st.heap.length + 1)),
        { st with heap := st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs] }) ∧
      fieldsGet (st.heap ++ [.arr [.ref "Array" b, .ref "Proc" p], .fields fs]) (st.heap.length + 1) = some fs ∧
      Env.lookup fs enumrRecv = .ref "Array" st.heap.length ∧ Env.lookup fs enumrMeth = .sym (sliceYName inv) := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h4, h5, h6⟩ := hms "Enumerator#initialize" (by decide)
  have ht := builtinEnumTarget_arrSliceE inv
  cases inv
  all_goals
    simp only [sliceEName, sliceYName, chunkWhileEName, sliceWhenEName, chunkWhileYName, sliceWhenYName,
      Bool.false_eq_true, ↓reduceIte] at ht h1 h2 h3 ⊢
    simp [dispatch, dispatchO]
    rw [table_succ]
    simp only [methodKey, String.reduceAppend] at ht h1 h2 h3
    simp [invokeO, methodKey, h1, h2, h3, procCallName, ht, invokeBuiltinO, invokeDefO, enumMethod, enumChunkEnumrE]
    simp only [Expr.hasProcRet, Expr.hasProcRetList, Bool.or_false, Bool.false_or, withHomeO_false]
    simp [denote, rubym, blockGivenM, blockMarker, selfVal, evalSelf, liftE, List.lookup, selfKey, denoteArgs_cons,
      denoteArgs_nil, newObj, ctorName, methodKey, symLit, var, Env.lookup, cmpA, arrLit, allocO, bindO]
    simp only [table_succ]
    simp [List.lookup, invokeO, h4, h5, h6, procCallName, builtinEnumTarget_enumrInit, invokeBuiltinO, invokeDefO, enumrInitM]
    have hpr2 : ((Expr.assign ctorKey ((Expr.var ctorKey).send "%alloc" [])).seq
                      ((Expr.ivarSet enumrRecv (Expr.var cmpA)).seq
                        ((Expr.ivarSet enumrMeth (Expr.var cmpB)).seq
                          ((Expr.ivarSet enumrArg (Expr.var enumE3)).seq (Expr.var ctorKey))))).hasProcRet = false := by decide
    simp only [hpr2, withHomeO_false]
    simp [denote, rubym, dispatch, dispatchO, allocName, allocO, ivarSet, ivarSetO, curRef, List.lookup, ctorKey, cmpA, cmpB,
      enumE3, Env.set, List.filter, fieldsGet, St.setHeap, denoteArgs_nil, enumrArg, enumrMeth, enumrRecv, Env.lookup]

end SpinelSem
