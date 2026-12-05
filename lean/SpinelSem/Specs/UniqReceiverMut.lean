import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UniqReceiverMut
import SpinelSem.UniqPlainLemmas

/-!
# tests/programs/uniq_receiver_mut.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UniqReceiverMut.Code.<メソッド名>`）と、
それが評価器と一致すること（`UniqReceiverMut.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UniqReceiverMut.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UniqReceiverMut

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/uniq_receiver_mut.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UniqReceiverMut.program =
      { stdout := "[[[1, 10], [2, 0]], {1 => 10, 2 => 0, 3 => 0, 4 => 0}]\n[[[7, 1]], {7 => 1}]\n[[[1, 3], [2, 4]], {1 => 6, 2 => 8, 3 => 12, 4 => 14}]\n[\"can't add a new key into hash during iteration\", {1 => 10, 2 => 20, 0 => -1}]\ncan't add a new key into hash during iteration\n2\n[[1, 1]]\n[[1, 2], [1, 2]]\n[[1, 12, 10], [1, 5, 12, 10, 50]]\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階92: 受け手に新しいキーを足すブロックの Hash#uniq

`hash_uniq_raise(h)` のブロック `{ |k, v| h[k + 100] = v; v }` は、`uniq` が回している Hash そのものに新しいキーを足そうとする。
`each` の間なので RuntimeError になる（`hashIterAddError`）。一般の仕様 `hash_uniq_blk_end` の「ブロックが例外を起こす」側を使い、
1回目のブロックで止まること、`uniq` も同じ例外で止まること、Hash は元のまま（`each` の数も元に戻る）であることを示す。
-/

/-- uniq_receiver_mut.rb のメソッド表（トップレベルのメソッドと `Bag`）。 -/
def urmMs : Methods := [UniqReceiverMut.«hash_uniq_zero_next», UniqReceiverMut.«hash_uniq_double»,
  UniqReceiverMut.«hash_uniq_add_key», UniqReceiverMut.«hash_uniq_raise», UniqReceiverMut.«hash_uniq_add_first»,
  UniqReceiverMut.«bag_uniq_pop», UniqReceiverMut.«bag_uniq_grow», UniqReceiverMut.«bag_uniq_raise»] ++
  UniqReceiverMut.«Bag».methodsIn []

theorem urmMs_huniq : NoDef urmMs "Hash#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `hash_uniq_raise` のブロックの本体。 -/
def raiseBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
  var "v"

/-- `hash_uniq_raise` のブロック `{ |k, v| h[k + 100] = v; v }` の1回: 組の配列 `[k0, v0]`（番地 `p`）を分解して受け、`each` の
途中の Hash（番地 `a`、`each` の数が 0 でない）にまだないキー `k0 + 100` を足そうとして RuntimeError で止まる。ヒープと出力は変えない。 -/
theorem raise_blk_step (call : Callee) (c : Ctx) {s : St} {E : Env} {F : List Env} {p a : Nat} {k0 : Int} {v0 : Value}
    {es : List (Value × Value)} {d : Value} {m : Nat}
    (hF : s.frames = E :: F) (hh : List.lookup "h" E = some (.ref "Hash" a)) (hp : arrGet s.heap p = some [.int k0, v0])
    (ha : s.heap[a]? = some (.hash es d (m + 1))) (hin : hashLookup es (.int (k0 + 100)) = none)
    (hfit : Fits c.mode (k0 + 100)) :
    ∃ s', yieldBlkO ["k", "v"] ["k", "v"] (raiseBody call c) [.ref "Array" p] s = (.error hashIterAddError, s') ∧
      s'.heap = s.heap ∧ s'.out = s.out := by
  rw [yieldBlkO_cons hF]
  have hsh : Env.lookup ((E.set "k" (.int k0)).set "v" v0) "h" = .ref "Hash" a := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hh]
  have hkk : Env.lookup ((E.set "k" (.int k0)).set "v" v0) "k" = .int k0 := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  have hg : hashGet s.heap a = some (es, d, m + 1) := by simp [hashGet, ha]
  have h100 : Fits c.mode 100 := fits_of_or (by cases c.mode <;> simp)
  simp [raiseBody, yieldArgs, hp, bindParams, RubyM.bind_run, bindO_ok, var_run, hsh, hkk, dispatch,
    dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hg, binop, binopO, evalBinOp_add hfit, lit_run h100, liftE,
    hashKeyIn, hashKeyLike, isNaNKey, hin, retToO, handleO, excO, hashIterAddError, hashKeyOk]

/-- **`hash_uniq_raise` の仕様**: 先頭の組のキーが Integer `k0` で、キー `k0 + 100` がまだない Hash（番地 `a`、組 `es`）について、
`hash_uniq_raise(h)`（`h.uniq { |k, v| h[k + 100] = v; v }`）は、1回目のブロックで RuntimeError（each の間に新しいキーを足した）で
止まる。出力は変えず、Hash は元のまま（組も `each` の数も同じ）。前提は、組の数が繰り返しの上限より小さく、Spinel モードでは
`k0 + 100` が Integer に収まること。 -/
theorem hash_uniq_raise_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k0 : Int) (v0 : Value)
    (c : Ctx) (st : St) (ha : hashGet st.heap a = some (es, d, n)) (h0 : es[0]? = some (.int k0, v0))
    (hin : hashLookup es (.int (k0 + 100)) = none) (hfit : Fits c.mode (k0 + 100)) (hfuel : es.length < c.fuel) :
    ∃ st', table urmMs (k + 2) "hash_uniq_raise" [.ref "Hash" a] c st = (.error hashIterAddError, st') ∧
      st'.out = st.out ∧ st'.heap[a]? = some (.hash es d n) := by
  have hb : ∃ S2, denote (table urmMs (k + 1)) UniqReceiverMut.«hash_uniq_raise».body c
      { st with env := ["h"].zip [Value.ref "Hash" a] } = (.error hashIterAddError, S2) ∧ S2.out = st.out ∧
      S2.heap[a]? = some (.hash es d n) := by
    rw [UniqReceiverMut.Code.«hash_uniq_raise_eq»]
    simp only [UniqReceiverMut.Code.«hash_uniq_raise», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "uniq" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    let E0 : Env := [("h", .ref "Hash" a)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] (raiseBody (table urmMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => i = 0 ∧ s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ m, s.heap[a]? = some (.hash es d m)
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧ ∃ m, s.heap[a]? = some (.hash es d m)
    have hA := heap_of_hashGet ha
    have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
    have hes0 : 0 < es.length := by
      rcases Nat.eq_zero_or_pos es.length with h | h
      · rw [List.length_eq_zero_iff.1 h] at h0; cases h0
      · exact h
    have hset : ∀ (H : Heap) j o (m : Nat), H[a]? = some (.hash es d m) → j ≠ a → (H.set j o)[a]? = some (.hash es d m) :=
      fun H j o m h hj => by rw [List.getElem?_set_ne hj]; exact h
    have hlen : (List.replicate es.length (Value.int 0)).length = es.length := List.length_replicate
    rcases hash_uniq_blk_end (ms := urmMs) (k := k) (c := c') (st := { S0 with frames := E0 :: st.frames })
      (W := fun _ => False) (J := J) (Q := Q) (es0 := es) (es := es) (ks := List.replicate es.length (.int 0))
      urmMs_huniq rfl ha rfl hfuel hlen
      (fun v hv => by rw [(List.mem_replicate.1 hv).2]; rfl)
      (by rw [List.countP_eq_zero.2 (fun v hv => by rw [(List.mem_replicate.1 hv).2]; decide)]; omega)
      (fun _ h => h.elim) (fun _ _ _ h => h)
      (fun _ _ t ⟨h1, h2, h3, m, h4⟩ => ⟨h1, h2, h3, m, by
        simp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1]; exact h4⟩)
      (fun _ _ j _ ⟨h1, h2, h3, m, h4⟩ hj => ⟨h1, h2, h3, m, hset _ _ _ _ h4 (by simp [S0] at hj; omega)⟩)
      (fun _ s es' m m' ⟨h1, h2, h3, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact ⟨h1, h2, h3, m', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h4).1⟩)
      (fun _ _ _ _ h => h)
      (fun _ s es' m m' ⟨h1, h2, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact ⟨h1, h2, m', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h4).1⟩)
      ⟨rfl, rfl, rfl, n, hA⟩
      (fun i hi s es' m ⟨h1, _, _, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact List.getElem?_eq_getElem hi)
      (by
        intro i hi s p es' ⟨hi0, ho, hF, m0, h4⟩ _ hsa hp
        subst hi0
        rw [hsa] at h4
        have hee : es' = es := by injection h4 with h4; injection h4
        subst es'
        have he0 : es[0] = (.int k0, v0) := by rw [List.getElem?_eq_getElem hes0] at h0; injection h0
        rw [he0] at hp
        obtain ⟨s', hrun, hh', ho'⟩ := raise_blk_step (table urmMs (k + 1)) c hF rfl hp hsa hin hfit
        refine .inr ⟨s', es, "RuntimeError", "can't add a new key into hash during iteration", .nil, hrun, ?_, ?_, rfl,
          ho'.trans ho, n + 1, ?_⟩
        · rw [hh']; exact HeapUpd.refl _ _
        · rw [hh']; exact hsa
        · rw [hh']; exact hsa) with
      ⟨_, _, _, _, _, _, _, _, hJ⟩ | ⟨e, s', hrun, -, ⟨es', hsa⟩, rfl, ho, m, hm⟩
    · exact absurd hJ.1 (by omega)
    · rw [hsa] at hm
      have hee : es' = es := by injection hm with hm; injection hm
      subst es'
      have hcb := callBlockO_exc (st := S0) hrun
      refine ⟨_, hcb, ho, ?_⟩
      simpa [excFix, popFrameSt] using hsa
  obtain ⟨S2, hb, ho, hsa⟩ := hb
  exact ⟨_, table_call_error (m := UniqReceiverMut.«hash_uniq_raise») rfl rfl hb (by simp [hashIterAddError]), by simpa [excFix,
    hashIterAddError] using ho, by simpa [excFix, hashIterAddError] using hsa⟩

/-!
### 段階93: 受け手の中の配列を書き換えるブロックの `include Enumerable` の uniq

`Bag#each`（`@xs.each { |x| yield x }`）は、組み込みの `Array#each` に任せるので、毎回いまの配列の `i` 番目を読み直す。
一般の補題 `each_ivar_arr_yieldsMW` から、受け手を読み直す `each` の高階の仕様 `EachYieldsMW` が出る（`bag_each_yieldsMW`）。
`bag_uniq_pop(b)` のブロック `{ |x| b.pop; x }` は、`Bag#pop` で中の配列の末尾を取り除く。`i` 番目を読む前の配列は前から
`n - i` 個なので、`uniq_pop_half`（uniq_mutating.rb）と同じく前から半分（切り上げ）だけを読む。一般の仕様 `enum_uniq_blk_mut_inv` に、
読む要素の列 `ys.take ((n + 1) / 2)` と、不変条件「`i` 番目を渡す前は、配列が `ys.take (n - i)`」を渡す。
-/

/-- **`Bag#each` の仕様**（高階、受け手を読み直す形）: 中の配列（番地 `pa`）の要素を、毎回いまの配列から読んで順にブロックに渡す。 -/
theorem bag_each_yieldsMW (fs : List (String × Value)) (pa : Nat) (xs : List Value) (k : Nat) (c : Ctx)
    (hxs : Env.lookup fs "@xs" = .ref "Array" pa) (hfuel : xs.length < c.fuel) :
    EachYieldsMW urmMs k "Bag" (.obj "Bag" fs) xs
      (fun i h => ∃ zs, arrGet h pa = some zs ∧ zs[i]? = xs[i]?)
      (fun h => ∃ zs, arrGet h pa = some zs ∧ zs.length ≤ xs.length) c :=
  each_ivar_arr_yieldsMW (m := { name := methodKey "Bag" "each", params := [selfKey], body := UniqReceiverMut.Bag.«each».body })
    (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl (by decide) hxs hfuel

/-- `Bag#pop`: 中の配列（番地 `pa`、空でない）の末尾を取り除いて返す。 -/
theorem bag_pop_call (k : Nat) (fs : List (String × Value)) {pa : Nat} {ys : List Value} {v : Value} (c : Ctx) (st : St)
    (hxs : Env.lookup fs "@xs" = .ref "Array" pa) (ha : arrGet st.heap pa = some (ys ++ [v])) :
    table urmMs (k + 1) (methodKey "Bag" "pop") [.obj "Bag" fs] c st = (.ok v, { st with heap := st.heap.set pa (.arr ys) }) := by
  have hcf : curFields [(selfKey, Value.obj "Bag" fs)] = some fs := by simp [curFields, List.lookup, ctorKey, selfKey]
  refine table_call (m := { name := methodKey "Bag" "pop", params := [selfKey], body := UniqReceiverMut.Bag.«pop».body })
    (st2 := { env := [(selfKey, .obj "Bag" fs)], out := st.out, heap := st.heap.set pa (.arr ys), frames := st.frames })
    (by with_unfolding_all rfl) rfl ?_
  rw [UniqReceiverMut.Code.Bag.«pop_eq»]
  simp only [UniqReceiverMut.Code.Bag.«pop», RubyM.bind_run, ivar_run_of (st := { st with env := [selfKey].zip [Value.obj "Bag" fs] }) "@xs" hcf,
    bindO_ok, hxs]
  simp [dispatch_array]
  exact arr_pop_run_snoc rfl ha

/-- `Bag#items`: 中の配列を返し、状態は変えない。 -/
theorem bag_items_call (k : Nat) (fs : List (String × Value)) (c : Ctx) (st : St) :
    table urmMs (k + 1) (methodKey "Bag" "items") [.obj "Bag" fs] c st = (.ok (Env.lookup fs "@xs"), st) := by
  have hcf : curFields [(selfKey, Value.obj "Bag" fs)] = some fs := by simp [curFields, List.lookup, ctorKey, selfKey]
  refine table_call_pure (m := { name := methodKey "Bag" "items", params := [selfKey], body := UniqReceiverMut.Bag.«items».body })
    { st with env := [(selfKey, .obj "Bag" fs)] } (by with_unfolding_all rfl) rfl ?_ rfl
  rw [UniqReceiverMut.Code.Bag.«items_eq»]
  exact ivar_run_of (st := { st with env := [selfKey].zip [Value.obj "Bag" fs] }) "@xs" hcf

/-- `bag_uniq_pop` のブロックの本体。 -/
def bagPopBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "b") "pop" []
  var "x"

/-- 中の配列が番地 `pa` の `Bag`。 -/
abbrev bag (pa : Nat) : Value := .obj "Bag" [("@xs", .ref "Array" pa)]

/-- `bag_uniq_pop` のブロック `{ |x| b.pop; x }` の1回: 呼び出し元の変数 `b` の `Bag` の中の配列（空でない）の末尾を取り除き、
受けた要素を返す。 -/
theorem bag_pop_blk_step (k : Nat) (c : Ctx) {s : St} {E : Env} {F : List Env} {pa : Nat} {ys : List Value} {v : Value}
    (x : Value) (hF : s.frames = E :: F) (hb : List.lookup "b" E = some (bag pa)) (hx : List.lookup "x" E = none)
    (ha : arrGet s.heap pa = some (ys ++ [v])) :
    ∃ E', yieldBlkO ["x"] ["x"] (bagPopBody (table urmMs (k + 1)) c) [x] s =
      (.ok x, { s with heap := s.heap.set pa (.arr ys), frames := E' :: F }) ∧
      List.lookup "b" E' = some (bag pa) ∧ List.lookup "x" E' = none := by
  refine ⟨restoreVars E ["x"] (E.set "x" x), ?_, ?_, ?_⟩
  · have hbB : (E.set "x" x).lookup "b" = bag pa := by
      apply Env.lookup_of_lookup; rw [lookup_set_ne _ _ (by decide), hb]
    have hxB : (E.set "x" x).lookup "x" = x := Env.lookup_of_lookup (lookup_set_self _ _ _)
    rw [yieldBlkO_cons hF]
    simp [bagPopBody, bindParams, yieldArgs_one, RubyM.bind_run, var_run, bindO_ok, hbB, dispatch, dispatchO, allocName]
    have hp := bag_pop_call k [("@xs", .ref "Array" pa)] c { env := E.set "x" x, out := s.out, heap := s.heap, frames := F } rfl ha
    simp [hp, bindO_ok, hxB, handleO, retToO, excO]
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_ne _ _ (by decide), hb]
  · exact restoreVars_lookup_none _ hx _ (.inr (by simp))

/-- **`bag_uniq_pop` の仕様**: どの要素も Hash のキーにできる値（`hashKeyOk`）の配列 `ys`（長さ `n`）を持つ `Bag` について、
`bag_uniq_pop(b)`（`r = b.uniq { |x| b.pop; x }; [r, b.items]`）は `[r, 中の配列]` の新しい配列を返す。`r` は前から `(n + 1) / 2` 個
（半分の切り上げ）のはじめて出た要素だけを残した列 `uniqL` の新しい配列で、中の配列には前から `n / 2` 個（半分の切り捨て）が残る。
`Array#uniq` と違い、要素が1つ以下でもブロックを呼ぶ（Enumerable#uniq の本体）。出力は変えない。前提は、要素の数が繰り返しの
上限より小さいこと。 -/
theorem bag_uniq_pop_call (k pa : Nat) (ys : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some ys) (hkey : ∀ v ∈ ys, hashKeyOk v = true) (hfuel : ys.length < c.fuel) :
    ∃ st' p, table urmMs (k + 3) "bag_uniq_pop" [bag pa] c st = (.ok (.ref "Array" p), st') ∧ st'.out = st.out ∧
      arrGet st'.heap p = some [.ref "Array" (st.heap.length + 1), .ref "Array" pa] ∧
      arrGet st'.heap (st.heap.length + 1) = some (uniqL (ys.take ((ys.length + 1) / 2))) ∧
      arrGet st'.heap pa = some (ys.take (ys.length / 2)) := by
  have hpa : pa < st.heap.length := arrGet_lt ha
  let n := ys.length
  let m := (n + 1) / 2
  have hb : ∃ S2 p, denote (table urmMs (k + 2)) UniqReceiverMut.«bag_uniq_pop».body c
      { st with env := ["b"].zip [bag pa] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Array" (st.heap.length + 1), .ref "Array" pa] ∧
      arrGet S2.heap (st.heap.length + 1) = some (uniqL (ys.take m)) ∧ arrGet S2.heap pa = some (ys.take (n / 2)) := by
    rw [UniqReceiverMut.Code.«bag_uniq_pop_eq»]
    simp only [UniqReceiverMut.Code.«bag_uniq_pop», RubyM.bind_run, var_run, bindO_ok]
    simp [Env.lookup]
    rw [sendBlock_obj _ _ _ (by decide)]
    simp only [blockM]
    let E0 : Env := [("b", bag pa)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (bagPopBody (table urmMs (k + 2)) c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ arrGet s.heap pa = some (ys.take (n - i)) ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "b" E = some (bag pa) ∧ List.lookup "x" E = none
    have hm : (ys.take m).length = m := by simp [m, n]; omega
    obtain ⟨s', hrun, -, -, hag, hJ⟩ := enum_uniq_blk_mut_inv (ms := urmMs) (k := k) (C := "Bag")
      (fs := [("@xs", .ref "Array" pa)]) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun j => j = pa) (J := J) (xs := ys.take m)
      (ks := ys.take m) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl
      (bag_each_yieldsMW _ pa _ k c' rfl (by rw [hm]; simp [c', m, n]; omega)) rfl
      (fun v hv => hashKeyLike_of_ok (hkey v (List.mem_of_mem_take hv)))
      (by rw [List.countP_eq_zero.2 (fun v hv => by simp [isNaNKey_of_ok (hkey v (List.mem_of_mem_take hv))])]; omega)
      (fun j hj => by subst hj; exact hpa)
      (fun _ _ _ h => h)
      (fun _ _ t ⟨h1, h2, h3⟩ => ⟨h1, arrGet_append_list h2 t, h3⟩)
      (fun _ _ j o ⟨h1, h2, h3⟩ hj => ⟨h1, by
        simp only; rw [arrGet_set_ne (by rcases hj with rfl | rfl <;> simp only [S0] <;> omega)]; exact h2, h3⟩)
      ⟨rfl, by simpa [n] using ha, E0, rfl, rfl, rfl⟩
      (by
        intro i hi s hJ _
        obtain ⟨-, h2, -⟩ := hJ
        rw [hm] at hi
        refine ⟨_, h2, ?_⟩
        simp only [m, n] at hi ⊢
        have hin : i < ys.length - i := by omega
        simp [hin, hi])
      (by
        intro s hJ _
        obtain ⟨-, h2, -⟩ := hJ
        refine ⟨_, h2, ?_⟩
        rw [hm]; simp [m, n]; omega)
      (by
        intro i hi s hJ _
        obtain ⟨ho, h2, E, hF, hb, hx⟩ := hJ
        rw [hm] at hi
        simp only [m, n] at hi
        have hlt : n - i - 1 < ys.length := by simp only [n]; omega
        have hsplit : ys.take (n - i) = ys.take (n - i - 1) ++ [ys[n - i - 1]] := by
          have e : n - i = (n - i - 1) + 1 := by omega
          have e2 : ys.take (n - i) = ys.take ((n - i - 1) + 1) := by rw [← e]
          rw [e2, List.take_add_one, List.getElem?_eq_getElem hlt]; simp
        rw [hsplit] at h2
        obtain ⟨E', hy, hb', hx'⟩ := bag_pop_blk_step (k + 1) c (ys.take m)[i] hF hb hx h2
        refine ⟨_, hy, rfl, HeapUpd.set (W := fun j => j = pa) (q := pa) rfl _, ho, ?_, E', rfl, hb', hx'⟩
        simp only
        rw [arrGet_set_self (arrGet_lt h2)]
        congr 2)
    obtain ⟨ho, h2, E, hF, hbE, -⟩ := hJ
    have hcb := callBlockO_ok (st := S0) hrun hF
    have hi := bag_items_call (k + 1) [("@xs", .ref "Array" pa)] c { s' with env := E.set "r" (.ref "Array" (S0.heap.length + 1)), frames := st.frames }
    refine ⟨⟨E.set "r" (.ref "Array" (S0.heap.length + 1)), s'.out,
      s'.heap ++ [.arr [.ref "Array" (S0.heap.length + 1), .ref "Array" pa]], st.frames⟩, s'.heap.length, ?_, ho, ?_, ?_, ?_⟩
    · have hbr : List.lookup "b" (E.set "r" (.ref "Array" (S0.heap.length + 1))) = some (bag pa) := by
        rw [lookup_set_ne _ _ (by decide), hbE]
      have hrr : List.lookup "r" (E.set "r" (.ref "Array" (S0.heap.length + 1))) = some (.ref "Array" (S0.heap.length + 1)) :=
        lookup_set_self _ _ _
      erw [hcb]
      simp only [bindO_ok, assign_run, hbr, hrr]
      simp [dispatch, dispatchO, allocName, hi, arrLit, allocO]
      rfl
    · simp [arrGet]; rfl
    · have hk : (ys.take m).map keyNorm = (ys.take m).map id :=
        List.map_congr_left (fun v hv => keyNorm_of_ok (hkey v (List.mem_of_mem_take hv)))
      rw [arrGet_append_list hag, hk, uniqKeysL_map, uniqByL_id]
    · have e : ys.length - min ((ys.length + 1) / 2) ys.length = ys.length / 2 := by omega
      have := arrGet_append_list h2 [.arr [.ref "Array" (S0.heap.length + 1), .ref "Array" pa]]
      simpa [n, m, e] using this
  obtain ⟨S2, p, hb, ho, hp, hag, hpa'⟩ := hb
  exact ⟨_, p, table_call (m := UniqReceiverMut.«bag_uniq_pop») rfl rfl hb, ho, hp, hag, hpa'⟩

end SpinelSem.Specs.UniqReceiverMut
