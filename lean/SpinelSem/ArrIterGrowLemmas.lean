import SpinelSem.LogicLemmas
import SpinelSem.SumLoopLemmas

/-!
# 受け手の配列を伸ばし続ける組み込みの繰り返し（each 以外）

docs/decisions/2026-12-11-array-iter-grow.md。組み込みの配列の `map`・`select`（`filter`）・`reject`・`count`・`sum`・
`each_with_index`・`each_with_object`・`inject`（`reduce`）は、`each` と同じく毎回いまの配列の `i` 番目を読み直す（`arrNext`。
CRuby の `rb_ary_collect` などもいまの長さを読み直す）。ブロックが受け手の配列を伸ばし続けると繰り返しは終わらない。

- `blockLoop_outOfFuel`: 繰り返し `next` の一般の形。上限より前のどの回でも次の要素があってブロックが成功すれば、上限で尽きる
- `ArrGrowStep`: 配列の `i` 番目をブロックに渡す1回が成功し続けるという前提（ブロックに渡す引数の形 `args` を選べる）
- `arr_iter_outOfFuel`: 要素1つを渡す `each`・`map`・`select`・`filter`・`reject`・`count`・`sum`（初期値あり・なし）
- `arr_ewi_outOfFuel`・`arr_ewo_outOfFuel`: 要素と添字を渡す `each_with_index`、要素と memo を渡す `each_with_object`
- `arr_inject_outOfFuel`: 累積値と要素を渡す `inject`・`reduce`（初期値あり。累積値ごとの不変条件で言う）
-/

namespace SpinelSem

/-- **終わらない繰り返し（一般の形）**: 上限 `B` より前のどの回 `i` でも、不変条件 `I i` のもとで `next` が要素 `x` を出し、
ブロックが `[x]` を受けて成功し `I (i + 1)` に進めるなら、繰り返しは上限で尽きる（`.outOfFuel`）。 -/
theorem blockLoop_outOfFuel {blk : List Value → St → Outcome Value} {next : Nat → St → Option Value} (B : Nat)
    (I : Nat → St → Prop)
    (hstep : ∀ i, i < B → ∀ s, I i s → ∃ x, next i s = some x ∧ ∃ v s', blk [x] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, i + n ≤ B → I i s → ∃ s', blockLoop blk next i n s = (.error .outOfFuel, s') := by
  intro n
  induction n with
  | zero => intro i s _ _; exact ⟨s, rfl⟩
  | succ n ih =>
    intro i s hn hI
    obtain ⟨x, hx, v, s1, h1, hI1⟩ := hstep i (by omega) s hI
    obtain ⟨s2, h2⟩ := ih (i + 1) s1 (by omega) hI1
    exact ⟨s2, by simp [blockLoop, hx, h1, h2]⟩

/-- 配列の繰り返しが上限 `B` まで続く前提: 上限より前のどの回 `i` でも、不変条件 `I i` のもとでいまの配列（番地 `b`）に `i` 番目
`x` があり、ブロックが `args i x` を受けて成功し `I (i + 1)` に進める。`args` はメソッドがブロックに渡す引数の形
（`each` などは `[x]`、`each_with_index` は `[x, i]`、`each_with_object(m)` は `[x, m]`）。 -/
def ArrGrowStep (blk : List Value → St → Outcome Value) (args : Nat → Value → List Value) (b B : Nat)
    (I : Nat → St → Prop) : Prop :=
  ∀ i, i < B → ∀ s, I i s → ∃ zs x, arrGet s.heap b = some zs ∧ zs[i]? = some x ∧
    ∃ v s', blk (args i x) s = (.ok v, s') ∧ I (i + 1) s'

/-- `blockLoop` を `catchBrkO` で受けた形が上限で尽きる。 -/
theorem catchBrkO_loop_outOfFuel {α : Type} {x : Outcome α} {k : α → St → Outcome Value}
    (h : ∃ s', x = (.error .outOfFuel, s')) : ∃ s', catchBrkO x k = (.error .outOfFuel, s') := by
  obtain ⟨s', rfl⟩ := h
  exact ⟨s', rfl⟩

/-- 要素1つをブロックに渡す配列の繰り返し（`select` と `filter` は添字を渡して読み直す形、`reject` は要素を後で残すかを決める形）。 -/
def ArrIter1 (f : String) (vs : List Value) : Prop :=
  (f = "each" ∨ f = "map" ∨ f = "select" ∨ f = "filter" ∨ f = "reject" ∨ f = "count" ∨ f = "sum") ∧ vs = [] ∨
    f = "sum" ∧ ∃ i, vs = [i]

/-- **終わらない配列の `each`・`map`・`select`・`filter`・`reject`・`count`・`sum`**: 上限 `bound` より前のどの回でも、いまの配列に
`i` 番目 `x` があってブロックが `[x]` を受けて成功するなら（`ArrGrowStep`）、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem arr_iter_outOfFuel {blk : List Value → St → Outcome Value} {b bound : Nat} {st : St} {f : String}
    {vs : List Value} (hf : ArrIter1 f vs) (I : Nat → St → Prop)
    (hstep : ArrGrowStep blk (fun _ x => [x]) b bound I) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) f vs st = (.error .outOfFuel, s') := by
  -- 要素をそのまま渡す形（each・map・count・sum）
  have hplain : ∃ s', blockLoop blk (arrNext b) 0 bound st = (.error .outOfFuel, s') :=
    blockLoop_outOfFuel bound I (fun i hi s hI => by
      obtain ⟨zs, x, hg, hx, hr⟩ := hstep i hi s hI
      exact ⟨x, by simp [arrNext, hg, hx], hr⟩) bound 0 st (by omega) h0
  -- 添字を渡して読み直す形（select・filter）
  have hsel : ∃ s', blockLoop (postBlk blk (arrIdxPre b) (arrSelPost b)) (arrIdxNext b) 0 bound st =
      (.error .outOfFuel, s') :=
    blockLoop_outOfFuel bound I (fun i hi s hI => by
      obtain ⟨zs, x, hg, hx, v, s', h1, hI1⟩ := hstep i hi s hI
      exact ⟨.int i, by simp [arrIdxNext, arrNext, hg, hx], arrSelPost b [.int i] [x] v s', s',
        by simp [postBlk, arrIdxPre, arrNext, hg, hx, h1], hI1⟩) bound 0 st (by omega) h0
  -- 要素を渡して後で残すかを決める形（reject）
  have hrej : ∃ s', blockLoop (postBlk blk preId (keepPost false)) (arrNext b) 0 bound st = (.error .outOfFuel, s') :=
    blockLoop_outOfFuel bound I (fun i hi s hI => by
      obtain ⟨zs, x, hg, hx, v, s', h1, hI1⟩ := hstep i hi s hI
      exact ⟨x, by simp [arrNext, hg, hx], keepPost false [x] [x] v s', s', by simp [postBlk, preId, h1], hI1⟩) bound 0 st (by omega) h0
  rcases hf with ⟨hf | hf | hf | hf | hf | hf | hf, rfl⟩ | ⟨rfl, i, rfl⟩ <;> try subst hf
  all_goals first
    | exact catchBrkO_loop_outOfFuel hplain
    | exact catchBrkO_loop_outOfFuel hsel
    | exact catchBrkO_loop_outOfFuel hrej
    | exact (catchBrkO_loop_outOfFuel (hplain.imp fun s' h => sumLoop_outOfFuel bound [] 0 st s' h)).imp fun _ h => sumStopO_of_iter h

/-- **終わらない配列の `each_with_index`**: 上限 `bound` より前のどの回でも、いまの配列に `i` 番目 `x` があってブロックが
`[x, i]` を受けて成功するなら、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem arr_ewi_outOfFuel {blk : List Value → St → Outcome Value} {b bound : Nat} {st : St} (I : Nat → St → Prop)
    (hstep : ArrGrowStep blk (fun i x => [x, .int i]) b bound I) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each_with_index" [] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := blockLoop_outOfFuel (blk := postBlk blk (idxPairPre (arrNext b)) valPost) (next := idxNext (arrNext b))
    bound I (fun i hi s hI => by
      obtain ⟨zs, x, hg, hx, v, s', h1, hI1⟩ := hstep i hi s hI
      exact ⟨.int i, by simp [idxNext, arrNext, hg, hx], valPost [.int i] [x, .int i] v s', s',
        by simp [postBlk, idxPairPre, arrNext, hg, hx, h1], hI1⟩) bound 0 st (by omega) h0
  exact ⟨s', by simp [blockSendO, eachIdxO, h]⟩

/-- **終わらない配列の `each_with_object(m)`**: 上限 `bound` より前のどの回でも、いまの配列に `i` 番目 `x` があってブロックが
`[x, m]` を受けて成功するなら、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem arr_ewo_outOfFuel {blk : List Value → St → Outcome Value} {b bound : Nat} {st : St} (m : Value)
    (I : Nat → St → Prop) (hstep : ArrGrowStep blk (fun _ x => [x, m]) b bound I) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each_with_object" [m] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := blockLoop_outOfFuel (blk := memoBlk blk m) (next := arrNext b) bound I (fun i hi s hI => by
      obtain ⟨zs, x, hg, hx, hr⟩ := hstep i hi s hI
      exact ⟨x, by simp [arrNext, hg, hx], by simpa [memoBlk] using hr⟩) bound 0 st (by omega) h0
  exact ⟨s', by simp [blockSendO, h]⟩

/-- `inject` の繰り返し（初期値ありの形）が上限で尽きる。不変条件 `I i acc` は `i` 回目の前の累積値 `acc` ごとに言う。 -/
theorem injLoop_arr_outOfFuel {blk : List Value → St → Outcome Value} {b : Nat} (B : Nat)
    (I : Nat → Value → St → Prop)
    (hstep : ∀ i, i < B → ∀ acc s, I i acc s → ∃ zs x, arrGet s.heap b = some zs ∧ zs[i]? = some x ∧
      ∃ v s', blk [acc, x] s = (.ok v, s') ∧ I (i + 1) v s') :
    ∀ n i acc s, i + n ≤ B → I i acc s → ∃ s', injLoop blk (arrNext b) i n (some acc) s = (.error .outOfFuel, s') := by
  intro n
  induction n with
  | zero => intro i acc s _ _; exact ⟨s, rfl⟩
  | succ n ih =>
    intro i acc s hn hI
    obtain ⟨zs, x, hg, hx, v, s1, h1, hI1⟩ := hstep i (by omega) acc s hI
    obtain ⟨s2, h2⟩ := ih (i + 1) v s1 (by omega) hI1
    exact ⟨s2, by simp [injLoop, arrNext, hg, hx, h1, h2]⟩

/-- **終わらない配列の `inject(init)`・`reduce(init)`**: 上限 `bound` より前のどの回でも、いまの配列に `i` 番目 `x` があって、
ブロックが累積値 `acc` と `x` を受けて成功するなら、呼び出しは上限で尽きる（`.outOfFuel`）。 -/
theorem arr_inject_outOfFuel {blk : List Value → St → Outcome Value} {b bound : Nat} {st : St} {f : String}
    (hf : f = "inject" ∨ f = "reduce") (init : Value) (I : Nat → Value → St → Prop)
    (hstep : ∀ i, i < bound → ∀ acc s, I i acc s → ∃ zs x, arrGet s.heap b = some zs ∧ zs[i]? = some x ∧
      ∃ v s', blk [acc, x] s = (.ok v, s') ∧ I (i + 1) v s')
    (h0 : I 0 init st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) f [init] st = (.error .outOfFuel, s') := by
  obtain ⟨s', h⟩ := injLoop_arr_outOfFuel bound I hstep bound 0 init st (by omega) h0
  rcases hf with rfl | rfl <;> exact ⟨s', by simp [blockSendO, injectO, h]⟩

end SpinelSem
