import SpinelSem.HashEachDeleteLemmas
import SpinelSem.SumLoopLemmas

/-!
# Hash の値を集める繰り返し（`map`・`count`・`sum`）の途中で組が消える補題

docs/decisions/2026-12-17-hash-delete-during-map.md の意味論で、ブロックが Hash の組を消し、値を書き換えてよい
`h.map { |k, v| ... }` などを、組ごとの不変条件で示す。不変条件は、何回目か・それまでに集めた値・状態の3つを取る。

- `blockLoop_hash_key_acc`: 繰り返しの本体。集めた値は、渡した組でのブロックの値を順に並べたもの（飛ばした組の印を除いたもの）
- `hashIterO_key_acc`: `hashIterO` を開いたもの。続き `k` には、集めた値をそのまま渡す
- `map_hash_key_acc`・`count_hash_key_acc`・`sum_hash_key_acc`: `map`・`count`・`sum` の形
- `blockLoop_hash_key_accW`・`hashIterO_key_accW`: 組の渡し方 `W` を選べる形（上の2つはその系）
- `map_assoc_hash_key_acc`・`count_assoc_hash_key_acc`・`sum_assoc_hash_key_acc`: 引数が1つのブロックの `map`・`count`・`sum`
  （組の新しい配列を1つ渡す `hashAssocBlk`。`sendBlock_hash_map_assoc` などで `sendBlock` から移る）
-/

namespace SpinelSem

/-- 値を集める `i` 回目からの繰り返し（ブロックが組を消し、値を書き換えてよい版）。`W` は、`hashEntry?` が読む組 `e` で `F e` を呼ぶもの
（`each`・`map` の `hashEntryBlk`、Enumerable の本体の `hashAssocBlk`）。いまの組 `es` のキーの並びは始めたときの組 `es₀` の
キーの並びの部分列で、ブロックは組を増やさない（組の数が減るか同じ）とする。`es₀` の `i` 番目のキーが残っていれば、そのキーのいまの組
`e` で `F` が成功し、値 `v`（飛ばした印ではない）を集めた値の後ろに足して `I (i + 1)` を保ち、消えていれば集めた値を変えずに
`I (i + 1)` が成り立つなら、繰り返しは `I es₀.length` で終わる。集めた値は印を除いたもので、最後に組の数が始めたときと同じなら
（何も消えていなければ）印はそもそも無い。 -/
theorem blockLoop_hash_key_accW {W : List Value → St → Outcome Value} {F : Value × Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} (hW : ∀ ws s e, hashEntry? a ws s = some e → W ws s = F e s)
    (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop)
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', F e s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s) :
    ∀ n i acc s es, es₀.length - i < n → i ≤ es₀.length → I i acc s → hashGet s.heap a = some (es, d, m) →
      ∃ ws s', blockLoop (hashSkipW es₀ a W) (timesNext es₀.length) i n s = (.ok ws, s') ∧
        I es₀.length (acc ++ ws.filter (fun r => !isSkipMark r)) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m) →
          es'.length ≤ es.length ∧ (es'.length = es₀.length → ws.filter (fun r => !isSkipMark r) = ws) := by
  intro n
  induction n with
  | zero => intro i acc s es h; omega
  | succ n ih =>
    intro i acc s es hn hi hI hg
    obtain ⟨es0, hg0, hsub⟩ := hh i acc s hI
    rw [hg] at hg0; cases hg0
    by_cases hlt : i < es₀.length
    · by_cases hm : es₀[i].1 ∈ es.map Prod.fst
      · obtain ⟨e, he, hk⟩ := List.mem_map.1 hm
        obtain ⟨v, s1, h1, hv, hI1, hl1⟩ := hstep i hlt acc s es e hI hg he hk
        obtain ⟨es1, hg1, -⟩ := hh (i + 1) _ s1 hI1
        obtain ⟨ws, s2, h2, hI2, hl2⟩ := ih (i + 1) (acc ++ [v]) s1 es1 (by omega) (by omega) hI1 hg1
        refine ⟨v :: ws, s2, ?_, ?_, ?_⟩
        · obtain ⟨j, hj1, hj2⟩ := hashSkipW_key_mem_entry (W := W) hnd hlt hg hsub he hk
          simp [blockLoop, timesNext, hlt, hj1, hW _ _ _ hj2, h1, h2]
        · simpa [List.filter_cons, hv] using hI2
        · intro es' hg'
          obtain ⟨hle, heq⟩ := hl2 es' hg'
          refine ⟨Nat.le_trans hle (hl1 es1 hg1), fun h => ?_⟩
          simp [hv, heq h]
      · obtain ⟨ws, s2, h2, hI2, hl2⟩ := ih (i + 1) acc s es (by omega) (by omega) (hskip i hlt acc s es hI hg hm) hg
        refine ⟨hashSkipMark :: ws, s2, ?_, ?_, ?_⟩
        · simp [blockLoop, timesNext, hlt, hashSkipW_key_not_mem hlt hg hsub hm, h2]
        · simpa [List.filter_cons, hashSkipMark, isSkipMark] using hI2
        · intro es' hg'
          obtain ⟨hle, -⟩ := hl2 es' hg'
          refine ⟨hle, fun h => absurd ?_ hm⟩
          have hsl := hsub.length_le
          simp only [List.length_map] at hsl
          rw [keys_eq_of_length hsub (by omega)]
          exact List.mem_map_of_mem (List.getElem_mem hlt)
    · have hi' : i = es₀.length := by omega
      subst hi'
      refine ⟨[], s, ?_, by simpa using hI, fun es' hg' => ?_⟩
      · simp [blockLoop, timesNext]
      · rw [hg] at hg'; cases hg'; simp

/-- `blockLoop_hash_key_accW` の、組のキーと値をブロックに渡す（`hashEntryBlk`）版。 -/
theorem blockLoop_hash_key_acc {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop)
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s) :
    ∀ n i acc s es, es₀.length - i < n → i ≤ es₀.length → I i acc s → hashGet s.heap a = some (es, d, m) →
      ∃ ws s', blockLoop (hashSkipW es₀ a (hashEntryBlk blk a)) (timesNext es₀.length) i n s = (.ok ws, s') ∧
        I es₀.length (acc ++ ws.filter (fun r => !isSkipMark r)) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m) →
          es'.length ≤ es.length ∧ (es'.length = es₀.length → ws.filter (fun r => !isSkipMark r) = ws) :=
  blockLoop_hash_key_accW (F := fun e s => blk [e.1, e.2] s) (fun ws s e h => by simp [hashEntryBlk, h]) hnd I hh hstep hskip

/-- 値を集める Hash の繰り返し `hashIterO`（ブロックが組を消し、値を書き換えてよい版。`W` と `F` は `blockLoop_hash_key_accW`）: 始めたときの組 `es₀` のキーが重ならず、
`each` の数を1つ増やした状態で `I 0 []` が成り立ち、各回が `blockLoop_hash_key_acc` の条件を満たすなら、続き `k` には、渡した組での
`F` の値を順に並べたもの `acc`（`I es₀.length acc s'` を満たす）を渡し、その後で `each` の数を1つ減らす。 -/
theorem hashIterO_key_accW {W : List Value → St → Outcome Value} {F : Value × Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {k : List Value → St → Outcome Value} {st : St}
    (hW : ∀ ws s e, hashEntry? a ws s = some e → W ws s = F e s) (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', F e s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      hashIterO W bound a k st = ((k acc s').1, hashIterSet (· - 1) a (k acc s').2) := by
  obtain ⟨es1, hg1, -⟩ := hh 0 [] _ hI0
  obtain ⟨ws, s', h, hI, hl⟩ :=
    blockLoop_hash_key_accW hW hnd I hh hstep hskip bound 0 [] _ es1 (by omega) (by omega) hI0 hg1
  obtain ⟨es', hg', -⟩ := hh _ _ s' hI
  have hdrop : hashDropSkips es₀ a ws s' = ws.filter (fun r => !isSkipMark r) := by
    unfold hashDropSkips
    simp only [hashGetF, hg']
    by_cases hlen : es'.length = es₀.length
    · simp [hlen, (hl es' hg').2 hlen]
    · simp [hlen]
  refine ⟨ws.filter (fun r => !isSkipMark r), s', by simpa using hI, ?_⟩
  simp [hashIterO, h0, h, hdrop]

/-- `hashIterO_key_accW` の、組のキーと値をブロックに渡す（`hashEntryBlk`）版。 -/
theorem hashIterO_key_acc {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {k : List Value → St → Outcome Value} {st : St}
    (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      hashIterO (hashEntryBlk blk a) bound a k st = ((k acc s').1, hashIterSet (· - 1) a (k acc s').2) :=
  hashIterO_key_accW (F := fun e s => blk [e.1, e.2] s) (fun ws s e h => by simp [hashEntryBlk, h]) hnd I h0 hh hstep
    hskip hbound hI0

/-- `h.map { |k, v| ... }`（ブロックが組を消し、値を書き換えてよい版）: 渡した組でのブロックの値を順に並べた新しい配列を返す。 -/
theorem map_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat} {es₀ : List (Value × Value)}
    {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      blockSendO mode blk bound (.ref "Hash" a) "map" [] st =
        (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) a { s' with heap := s'.heap ++ [.arr acc] }) := by
  obtain ⟨acc, s', hI, h⟩ := hashIterO_key_acc (k := fun rs st' => allocO "Array" (.arr rs) st') hnd I h0 hh hstep
    hskip hbound hI0
  exact ⟨acc, s', hI, by simpa [blockSendO, allocO] using h⟩

/-- `h.count { |k, v| ... }`（ブロックが組を消し、値を書き換えてよい版）: 渡した組でのブロックの値のうち真のものの数。 -/
theorem count_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es₀ : List (Value × Value)} {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      blockSendO mode blk bound (.ref "Hash" a) "count" [] st =
        (.ok (.int (acc.countP Value.truthy)), hashIterSet (· - 1) a s') := by
  obtain ⟨acc, s', hI, h⟩ := hashIterO_key_acc (k := countTruthy) hnd I h0 hh hstep hskip hbound hI0
  exact ⟨acc, s', hI, by simpa [blockSendO, countTruthy] using h⟩

/-- `h.sum { |k, v| ... }`（ブロックが組を消し、値を書き換えてよい版）: 渡した組でのブロックの値を 0 に順に足したもの（`blockSumO`）。 -/
theorem sum_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es₀ : List (Value × Value)} {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [e.1, e.2] s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧ ((∀ m, (blockSumO mode (.int 0) acc s').1 ≠ .error (.outOfModel m)) →
      blockSendO mode blk bound (.ref "Hash" a) "sum" [] st =
        ((blockSumO mode (.int 0) acc s').1, hashIterSet (· - 1) a (blockSumO mode (.int 0) acc s').2)) := by
  have hk := fun k => hashIterO_key_acc (k := k) hnd I h0 hh hstep hskip hbound hI0
  obtain ⟨acc, s', hI, h⟩ := hk (blockSumO mode (.int 0))
  obtain ⟨_, _, -, h1⟩ := hk (fun _ s => (.ok .nil, s))
  obtain ⟨_, _, -, h2⟩ := hk (fun _ s => (.ok (.int 0), s))
  exact ⟨acc, s', hI, fun hr => by simpa [blockSendO, hashSumIterO_eq (by rw [h1]) (by rw [h2]) (by rw [h]; exact hr)] using h⟩

/-! ### 引数が1つのブロック（`%map_assoc`・`%count_assoc`・`%sum_assoc`。組の新しい配列 `[k, v]` を1つ渡す） -/

instance instEnumBuiltinHashMapAssoc : EnumBuiltin "Hash" "%map_assoc" true := ⟨by decide, by decide⟩

/-- 引数が1つのブロックを渡す Hash の `map` は、組の配列を1つ渡す `%map_assoc` になる（`pairRename`）。 -/
theorem sendBlock_hash_map_assoc (call : Callee) (a : Nat) (p : String) (ls : List String) (body : RubyM Value) (c : Ctx)
    (st : St) :
    sendBlock call (.ref "Hash" a) "map" [] (blockM [p] ls body) c st =
      blockSendO c.mode (fun ws s => (blockM [p] ls body).run ws c s) c.fuel (.ref "Hash" a) "%map_assoc" [] st := by
  have h : enumFallback "Hash" "%map_assoc" true = false := by decide
  simp [sendBlock, blockDispatchO, pairBlockName, pairRename, blockM, h]

/-- `%count_assoc` は、組の配列を渡す繰り返しで真の値を数える。 -/
theorem blockSendO_count_assoc {mode : IntMode} {blk : List Value → St → Outcome Value} {bound a : Nat} {st : St} :
    blockSendO mode blk bound (.ref "Hash" a) "%count_assoc" [] st = hashIterO (hashAssocBlk blk a) bound a countTruthy st := rfl

/-- `%sum_assoc` は、組の配列を渡す繰り返しのブロックの値を 0 に順に足す。 -/
theorem blockSendO_sum_assoc {mode : IntMode} {blk : List Value → St → Outcome Value} {bound a : Nat} {st : St} :
    blockSendO mode blk bound (.ref "Hash" a) "%sum_assoc" [] st =
      hashSumIterO (hashAssocBlk blk a) bound a (blockSumO mode (.int 0)) st := rfl

/-- 引数が1つのブロックを渡す Hash の `count` は、組の配列を1つ渡す `%count_assoc` になる（`pairRename`）。 -/
theorem sendBlock_hash_count_assoc (call : Callee) (a : Nat) (p : String) (ls : List String) (body : RubyM Value) (c : Ctx)
    (st : St) :
    sendBlock call (.ref "Hash" a) "count" [] (blockM [p] ls body) c st =
      blockSendO c.mode (fun ws s => (blockM [p] ls body).run ws c s) c.fuel (.ref "Hash" a) "%count_assoc" [] st := by
  have h : enumFallback "Hash" "%count_assoc" true = false := by decide
  simp [sendBlock, blockDispatchO, pairBlockName, pairRename, blockM, h]

/-- 引数が1つのブロックを渡す Hash の `sum` は、組の配列を1つ渡す `%sum_assoc` になる（`pairRename`）。 -/
theorem sendBlock_hash_sum_assoc (call : Callee) (a : Nat) (p : String) (ls : List String) (body : RubyM Value) (c : Ctx)
    (vs : List Value) (st : St) :
    sendBlock call (.ref "Hash" a) "sum" vs (blockM [p] ls body) c st =
      blockSendO c.mode (fun ws s => (blockM [p] ls body).run ws c s) c.fuel (.ref "Hash" a) "%sum_assoc" vs st := by
  have h : enumFallback "Hash" "%sum_assoc" true = false := by decide
  simp [sendBlock, blockDispatchO, pairBlockName, pairRename, blockM, h]

/-- 引数が1つのブロックの `h.map { |e| ... }`・`h.map { |(k, v)| ... }`（`%map_assoc`。ブロックが組を消し、値を書き換えてよい版）:
各回はいまの組 `e` の新しい配列 `[e.1, e.2]` をヒープの末尾に置いてブロックに渡す（`hashAssocBlk`）。渡した組でのブロックの値を
順に並べた新しい配列を返す。 -/
theorem map_assoc_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es₀ : List (Value × Value)} {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      blockSendO mode blk bound (.ref "Hash" a) "%map_assoc" [] st =
        (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) a { s' with heap := s'.heap ++ [.arr acc] }) := by
  obtain ⟨acc, s', hI, h⟩ := hashIterO_key_accW (W := hashAssocBlk blk a)
    (F := fun e s => blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] })
    (k := fun rs st' => allocO "Array" (.arr rs) st') (fun ws s e he => by simp [hashAssocBlk, he, allocO, bindO])
    hnd I h0 hh hstep hskip hbound hI0
  exact ⟨acc, s', hI, by simpa [blockSendO, stepMoreO, hashBangSendO, allocO] using h⟩

/-- 引数が1つのブロックの `h.count { |e| ... }`（`%count_assoc`。ブロックが組を消し、値を書き換えてよい版）: 渡した組での
ブロックの値のうち真のものの数。 -/
theorem count_assoc_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es₀ : List (Value × Value)} {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧
      blockSendO mode blk bound (.ref "Hash" a) "%count_assoc" [] st =
        (.ok (.int (acc.countP Value.truthy)), hashIterSet (· - 1) a s') := by
  obtain ⟨acc, s', hI, h⟩ := hashIterO_key_accW (W := hashAssocBlk blk a)
    (F := fun e s => blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] })
    (k := countTruthy) (fun ws s e he => by simp [hashAssocBlk, he, allocO, bindO])
    hnd I h0 hh hstep hskip hbound hI0
  exact ⟨acc, s', hI, by simpa [blockSendO, stepMoreO, hashBangSendO, countTruthy] using h⟩

/-- 引数が1つのブロックの `h.sum { |e| ... }`・`h.sum { |(k, v)| ... }`（`%sum_assoc`。ブロックが組を消し、値を書き換えてよい版）:
渡した組でのブロックの値を 0 に順に足したもの（`blockSumO`）。 -/
theorem sum_assoc_hash_key_acc {mode : IntMode} {blk : List Value → St → Outcome Value} {a : Nat}
    {es₀ : List (Value × Value)} {d : Value} {m : Nat} {bound : Nat} {st : St} (hnd : (es₀.map Prod.fst).Nodup)
    (I : Nat → List Value → St → Prop) (h0 : hashGet st.heap a = some (es₀, d, m))
    (hh : ∀ i acc s, I i acc s →
      ∃ es, hashGet s.heap a = some (es, d, m + 1) ∧ (es.map Prod.fst).Sublist (es₀.map Prod.fst))
    (hstep : ∀ i (hi : i < es₀.length) acc s es e, I i acc s → hashGet s.heap a = some (es, d, m + 1) → e ∈ es →
      e.1 = es₀[i].1 →
      ∃ v s', blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es', hashGet s'.heap a = some (es', d, m + 1) → es'.length ≤ es.length)
    (hskip : ∀ i (hi : i < es₀.length) acc s es, I i acc s → hashGet s.heap a = some (es, d, m + 1) →
      es₀[i].1 ∉ es.map Prod.fst → I (i + 1) acc s)
    (hbound : es₀.length < bound) (hI0 : I 0 [] (hashIterSet (· + 1) a st)) :
    ∃ acc s', I es₀.length acc s' ∧ ((∀ m, (blockSumO mode (.int 0) acc s').1 ≠ .error (.outOfModel m)) →
      blockSendO mode blk bound (.ref "Hash" a) "%sum_assoc" [] st =
        ((blockSumO mode (.int 0) acc s').1, hashIterSet (· - 1) a (blockSumO mode (.int 0) acc s').2)) := by
  have hk := fun k => hashIterO_key_accW (k := k) (W := hashAssocBlk blk a)
    (F := fun e s => blk [.ref "Array" s.heap.length] { s with heap := s.heap ++ [.arr [e.1, e.2]] })
    (fun ws s e he => by simp [hashAssocBlk, he, allocO, bindO]) hnd I h0 hh hstep hskip hbound hI0
  obtain ⟨acc, s', hI, h⟩ := hk (blockSumO mode (.int 0))
  obtain ⟨_, _, -, h1⟩ := hk (fun _ s => (.ok .nil, s))
  obtain ⟨_, _, -, h2⟩ := hk (fun _ s => (.ok (.int 0), s))
  exact ⟨acc, s', hI, fun hr => by
    simpa [blockSendO, stepMoreO, hashBangSendO, hashSumIterO_eq (by rw [h1]) (by rw [h2]) (by rw [h]; exact hr)] using h⟩

end SpinelSem
