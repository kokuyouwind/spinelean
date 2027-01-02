import SpinelSem.ArgErrorLemmas
import SpinelSem.DenoteProof

/-!
# ブロックの本体がよく振る舞うこと（実証「Integer#times の裏づけ」。docs/decisions/2026-12-02-int-times-demo.md）

`yield` で呼ぶブロック（`yieldBlkO`）は、ブロックの `break` と `return` を、呼び出しの印 `d`（`frames` の長さ）をつけた
`brkOut d`・`retOut d` にして伝え、ブロックを渡した呼び出し（`callBlockO`）が印を見て受け止める。組み込みのブロック（`blockO`）は
印を使わない。二つが同じに振る舞うのは、ブロックの本体が「正常に終わるか `next`・`break` で終わるときは `frames` を変えず、
外側の呼び出しの印 `brkOut d`・`retOut d`（`d` がこの呼び出しのもの）を自分から出さない」とき（`BlockRunOk`）。

Ruby のソースから読んだブロックの本体はいつもそうだと考えているが、意味論のすべての式について一般には証明していない
（メソッドの本体に直接 `break` を書いた AST では成り立たない。Ruby はそれを構文エラーにする）。
ここでは、リテラル・変数・代入・演算・`if`・並び・`&&`・`||`・`!`・`puts`・式展開・`next`・`break`・`return` でできた本体（`tame`）
について証明する（`blockRunOk_of_tame`）。
-/

namespace SpinelSem.BlockRun

open SpinelSem

/-- ブロックの本体 `run` が、`frames` が `F` の状態から始めたとき、よく振る舞う: 正常に終わるか `next`・`break`・例外で終わるなら
`frames` は `F` のまま、`brkOut d`・`retOut d` を出すなら `d` は `F` の長さ（この呼び出しの印）でない。
例外の場合を足した（意味論のブロックが例外のときに `frames` を入ったときのものに戻さなくなったため）。 -/
def BlockRunOk (F : List Env) (run : St → Outcome Value) : Prop :=
  ∀ s, s.frames = F →
    (∀ v s', run s = (.ok v, s') → s'.frames = F) ∧
    (∀ v s', run s = (.error (.next v), s') → s'.frames = F) ∧
    (∀ v s', run s = (.error (.brk v), s') → s'.frames = F) ∧
    (∀ d v s', run s = (.error (.brkOut d v), s') → d ≠ F.length) ∧
    (∀ d v s', run s = (.error (.retOut d v), s') → d ≠ F.length) ∧
    (∀ c m r s', run s = (.error (.exc c m r), s') → s'.frames = F)

section Shape
variable {mode : IntMode} {ms : Methods}

theorem eval_var_succ {F : Nat} {x : String} {st : St} {bk : Option Blk} :
    eval mode ms (F + 1) (.var x) st bk = (.ok (st.env.lookup x), st) := by
  simp only [eval]

theorem eval_int_succ {F : Nat} {n : Int} {st : St} {bk : Option Blk} :
    eval mode ms (F + 1) (.int n) st bk = (.ok (.int n), st) := by
  simp only [eval]

theorem evalArgs_nil_succ {F : Nat} {st : St} {bk : Option Blk} :
    evalArgs mode ms (F + 1) [] st bk = (.ok [], st) := by
  simp only [evalArgs]

theorem handleO_plain {e : Error} (h1 : ∀ v, e ≠ .next v) (h2 : ∀ v, e ≠ .brk v) (s : St)
    (k kb : Value → St → Outcome Value) : handleO (.error e, s) k kb = (.error e, s) := by
  cases e <;> simp_all [handleO]


theorem catchRetO_plain {e : Error} (h : ∀ v, e ≠ .ret v) (s : St) : catchRetO (.error e, s) = (.error e, s) := by
  cases e <;> simp_all [catchRetO]

theorem catchBrkO_plain {α : Type} {e : Error} (h : ∀ v, e ≠ .brk v) (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error e, s) k = (.error e, s) := by
  cases e <;> simp_all [catchBrkO]


end Shape

/-! ## 純粋な計算は呼び出しの印を出さない -/

/-- 呼び出しの印をつけた失敗（`brkOut`・`retOut`）。 -/
def isOut : Error → Bool
  | .brkOut _ _ | .retOut _ _ => true
  | _ => false

/-- 失敗しても、呼び出しの印をつけた失敗ではない。 -/
def NoOut (x : Except Error α) : Prop := ∀ e, x = .error e → isOut e = false

macro "noout_tac" : tactic => `(tactic| (intro e h; (repeat' split at h) <;> first | (cases h; rfl) | simp_all [isOut] | (injection h with h; subst h; rfl)))

theorem check_noOut (mode : IntMode) (o : String) (n : Int) : NoOut (mode.check o n) := by
  unfold IntMode.check
  split
  · intro e h; cases h
  · split <;> (intro e h; first | cases h; rfl | cases h)

theorem checkArgs_noOut (mode : IntMode) (o : String) (args : List Int) (n : Int) : NoOut (mode.checkArgs o args n) := by
  unfold IntMode.checkArgs
  split
  · exact check_noOut _ _ _
  · intro e h; cases h

theorem intBinOp_noOut (mode : IntMode) (op : BinOp) (a b : Int) : NoOut (intBinOp mode op a b) := by
  unfold intBinOp
  cases op <;> simp only <;> first | exact checkArgs_noOut _ _ _ _ | (intro e h; (repeat' split at h) <;> first | exact checkArgs_noOut _ _ _ _ e h | (cases h; rfl) | simp_all)

theorem noOut_map {α β : Type} {x : Except Error α} (f : α → β) (h : NoOut x) : NoOut (x.map f) := by
  intro e he
  cases x with
  | ok a => simp [Except.map] at he
  | error e' => simp [Except.map] at he; subst he; exact h _ rfl

theorem noOut_bind {α β : Type} {x : Except Error α} {f : α → Except Error β} (h : NoOut x) (hf : ∀ a, NoOut (f a)) :
    NoOut (x.bind f) := by
  intro e he
  cases x with
  | ok a => exact hf a e he
  | error e' => cases he; exact h _ rfl

theorem fmtIntArg_noOut (v : Value) : NoOut (fmtIntArg v) := by
  unfold fmtIntArg; noout_tac

theorem fmtFloatArg_noOut (v : Value) : NoOut (fmtFloatArg v) := by
  unfold fmtFloatArg; noout_tac

theorem fmtOne_noOut (sp : FmtSpec) (v : Value) : NoOut (fmtOne sp v) := by
  intro e h
  unfold fmtOne at h
  split at h
  · split at h <;> cases h; rfl
  · split at h
    · split at h
      · cases h
      · split at h
        · split at h <;> cases h; rfl
        · rename_i he; cases h; exact fmtFloatArg_noOut _ _ he
    · split at h
      · split at h <;> cases h; rfl
      · rename_i he; cases h; exact fmtIntArg_noOut v _ he

theorem fmtPieces_noOut : ∀ (ps : List FmtPiece) (vs : List Value), NoOut (fmtPieces ps vs)
  | [], _ => by intro e h; simp [fmtPieces] at h
  | .lit _ :: ps, vs => by rw [fmtPieces]; exact noOut_map _ (fmtPieces_noOut ps vs)
  | .spec _ :: _, [] => by intro e h; simp [fmtPieces] at h; subst h; rfl
  | .spec sp :: ps, v :: vs => by
    intro e h
    rw [fmtPieces] at h
    split at h
    · exact noOut_map _ (fmtPieces_noOut ps vs) e h
    · rename_i e' he; cases h; exact fmtOne_noOut sp v _ he

theorem formatE_noOut (fmt : String) (vs : List Value) : NoOut (formatE fmt vs) := by
  intro e h
  unfold formatE at h
  split at h
  · exact noOut_map _ (fmtPieces_noOut _ vs) e h
  · cases h; rfl

theorem isOut_timesHugeE (mode : IntMode) (c : String) (len cap : Nat) (n : Int) : isOut (timesHugeE mode c len cap n) = false := by
  unfold timesHugeE
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem isOut_argErr?_getD (c f : String) (vs : List Value) (d : Error) (hd : isOut d = false) :
    isOut ((argErr? c f vs).getD d) = false := by
  rcases argErr?_getD c f vs d with ⟨_, _, h⟩ | h <;> rw [h]
  · rfl
  · exact hd

theorem isOut_argMiss (c f : String) (vs : List Value) (why : String) : isOut (argMiss c f vs why) = false :=
  isOut_argErr?_getD c f vs _ rfl

theorem cpxRealE_noOut (into : String) (fs : List (String × Value)) : NoOut (cpxRealE into fs) := by
  unfold cpxRealE
  intro e h
  (repeat' split at h) <;> first | (cases h; rfl) | cases h

theorem numToLongE_noOut (w : Value) : NoOut (numToLongE w) := by
  unfold numToLongE
  intro e h
  split at h
  case h_6 =>
    rename_i fs
    cases hr : cpxRealE "Integer" fs with
    | error e' => rw [hr] at h; cases h; exact cpxRealE_noOut _ _ _ hr
    | ok r => rw [hr] at h; simp only [Except.bind] at h; (repeat' split at h) <;> cases h <;> rfl
  all_goals (repeat' split at h) <;> cases h <;> first | rfl | exact isOut_argMiss _ _ _ _

theorem strTimesE_noOut (mode : IntMode) (a : String) (n : Int) : NoOut (strTimesE mode a n) := by
  unfold strTimesE
  intro e h
  split at h
  · cases h; split <;> rfl
  · split at h
    · split at h
      · cases h
      · cases h; exact isOut_timesHugeE _ _ _ _ _
    · cases h

theorem strBinOp_noOut (op : BinOp) (a : String) (w : Value) (mode : IntMode) : NoOut (strBinOp op a w mode) := by
  unfold strBinOp
  intro e h
  split at h
  case h_8 => exact strTimesE_noOut _ _ _ _ h
  all_goals (repeat' split at h) <;> first | (cases hr : numToLongE w with
      | error e' => rw [hr] at h; cases h; exact numToLongE_noOut _ _ hr
      | ok n => rw [hr] at h; exact strTimesE_noOut _ _ _ _ h) | (cases h; exact isOut_timesHugeE _ _ _ _ _) | (cases h; exact isOut_argMiss _ _ _ _) | exact formatE_noOut _ _ e h | (cases h; rfl) | simp_all | (injection h with h; subst h; rfl)

theorem isOut_coerceErr (w : Value) (cls : String) : isOut (coerceErr w cls) = false := by
  unfold coerceErr; split <;> rfl

theorem isOut_strValErr (op : String) (v w : Value) : isOut (strValErr op v w) = false := by
  unfold strValErr; split <;> rfl

theorem floatArgE_noOut (cls : String) (w : Value) : NoOut (floatArgE cls w) := by
  unfold floatArgE ratToFloatE
  intro e h
  (repeat' split at h) <;> first | (cases h; exact isOut_coerceErr _ _) | (cases h; rfl) | (cases h; done) | simp_all

theorem numRatEqE_noOut (x : Value) (n d : Int) : NoOut (numRatEqE x n d) := by
  unfold numRatEqE
  split
  · intro e h; cases h
  · refine noOut_map _ ?_
    unfold ratToFloatE; noout_tac

theorem numObjEqE_noOut (x w : Value) : NoOut (numObjEqE x w) := by
  intro e h
  unfold numObjEqE at h
  (repeat' split at h) <;> first | exact numRatEqE_noOut _ _ _ e h | (cases h; rfl) | (cases h; done)

theorem numMixedEqE_noOut (v w : Value) : NoOut (numMixedEqE v w) := by
  unfold numMixedEqE; split <;> exact numObjEqE_noOut _ _

theorem floatBinOp_noOut (mode : IntMode) (op : BinOp) (v w : Value) : NoOut (floatBinOp mode op v w) := by
  intro e h
  unfold floatBinOp at h
  (repeat' split at h) <;> first
    | (cases h; rfl)
    | (cases h; done)
    | (cases h; exact isOut_coerceErr _ _)
    | exact noOut_map _ (numMixedEqE_noOut _ _) e h
    | exact noOut_map _ (floatArgE_noOut _ _) e h
    | (refine noOut_bind (floatArgE_noOut _ _) (fun b => ?_) e h; noout_tac)

theorem objEq_noOut (v w : Value) : NoOut (objEq v w) := by
  unfold objEq; noout_tac

theorem binEq_noOut (hp : Heap) (v w : Value) : NoOut (binEq hp v w) := by
  intro e h
  unfold binEq binEq.binEq' at h
  (repeat' split at h) <;> (try dsimp only at h) <;> (try split at h) <;> first | (cases h; rfl) | simp_all

theorem frangeBinOp_noOut (op : BinOp) (v w : Value) : NoOut (frangeBinOp op v w) := by
  unfold frangeBinOp; noout_tac

theorem evalBinOp_noOut (mode : IntMode) (op : BinOp) (a b : Value) : NoOut (evalBinOp mode op a b) := by
  unfold evalBinOp
  split
  · exact intBinOp_noOut _ _ _ _
  · exact floatBinOp_noOut _ _ _ _
  · exact floatBinOp_noOut _ _ _ _
  · exact frangeBinOp_noOut _ _ _
  · exact frangeBinOp_noOut _ _ _
  · intro e h
    split at h
    · split at h
      · cases hq : objEq _ _ <;> rw [hq] at h <;> simp [Except.map] at h
        subst h; exact objEq_noOut _ _ _ hq
      · split at h
        · cases h; exact isOut_strValErr _ _ _
        · split at h
          · exact noOut_map _ (numMixedEqE_noOut _ _) e h
          · cases h
    · split at h
      · cases hq : objEq _ _ <;> rw [hq] at h <;> simp [Except.map] at h
        subst h; exact objEq_noOut _ _ _ hq
      · split at h
        · cases h; exact isOut_strValErr _ _ _
        · split at h
          · exact noOut_map _ (numMixedEqE_noOut _ _) e h
          · cases h
    · split at h
      · exact strBinOp_noOut _ _ _ _ e h
      all_goals (repeat' split at h) <;> first | (cases h; rfl) | (cases h; exact isOut_coerceErr _ _) | (cases h; exact isOut_argMiss _ _ _ _) |
        (cases h; exact isOut_argErr?_getD _ _ _ _ rfl) | simp_all [isOut]

theorem evalLit_noOut (mode : IntMode) (n : Int) : NoOut (evalLit mode n) := by
  cases mode <;> intro e h <;> cases h

theorem evalStr_noOut (s : String) : NoOut (evalStr s) := by
  unfold evalStr; noout_tac

theorem evalNeg_noOut (mode : IntMode) (v : Value) : NoOut (evalNeg mode v) := by
  unfold evalNeg
  split
  · exact checkArgs_noOut _ _ _ _
  all_goals noout_tac

/-! ## frames を変えず、呼び出しの印を出さない結果 -/

/-- frames を変えず、`brkOut`・`retOut` を出さない結果。 -/
def Good (F : List Env) (r : Outcome α) : Prop :=
  r.2.frames = F ∧ ∀ d v, r.1 ≠ .error (.brkOut d v) ∧ r.1 ≠ .error (.retOut d v)

theorem Good.bindO {F : List Env} {x : Outcome α} {k : α → St → Outcome β} (hx : Good F x)
    (hk : ∀ a s, s.frames = F → Good F (k a s)) : Good F (bindO x k) := by
  rcases x with ⟨_ | a, s⟩
  · exact ⟨hx.1, fun d v => ⟨fun h => (hx.2 d v).1 (by cases h; rfl), fun h => (hx.2 d v).2 (by cases h; rfl)⟩⟩
  · exact hk a s hx.1

theorem Good.liftE {F : List Env} {st : St} (h : st.frames = F) {x : Except Error α} (hx : NoOut x) :
    Good F (liftE st x) := by
  cases x with
  | ok a => exact ⟨h, fun _ _ => ⟨by simp [SpinelSem.liftE], by simp [SpinelSem.liftE]⟩⟩
  | error e =>
    have := hx e rfl
    refine ⟨h, fun d v => ⟨fun h' => ?_, fun h' => ?_⟩⟩ <;> simp [SpinelSem.liftE] at h' <;> subst h' <;> simp [isOut] at this

theorem Good.ok {F : List Env} {st : St} (h : st.frames = F) (a : α) : Good F ((.ok a, st) : Outcome α) :=
  ⟨h, fun _ _ => ⟨by simp, by simp⟩⟩

theorem Good.err {F : List Env} {st : St} (h : st.frames = F) {e : Error} (he : ∀ d v, e ≠ .brkOut d v ∧ e ≠ .retOut d v) :
    Good F ((.error e, st) : Outcome α) :=
  ⟨h, fun d v => ⟨fun h' => (he d v).1 (by cases h'; rfl), fun h' => (he d v).2 (by cases h'; rfl)⟩⟩

/-- 単項の `-x`（書き換えできる String は中身を読むだけ）。 -/
theorem negO_good {F : List Env} {st : St} (h : st.frames = F) (mode : IntMode) (v : Value) : Good F (negO mode v st) := by
  unfold negO
  split
  · split
    · exact Good.ok h _
    · exact Good.err h (fun _ _ => ⟨by simp [danglingError], by simp [danglingError]⟩)
  · exact Good.liftE h (evalNeg_noOut _ _)

theorem allM_noOut {f : String → Except Error Bool} (hf : ∀ x, NoOut (f x)) : ∀ xs : List String, NoOut (xs.allM f)
  | [] => by intro e h; simp [List.allM] at h; cases h
  | x :: xs => by
    intro e h
    simp only [List.allM] at h
    cases hx : f x with
    | error e' => rw [hx] at h; injection h with h; rw [← h]; exact hf x e' hx
    | ok b =>
      rw [hx] at h
      cases b
      · cases h
      · exact allM_noOut hf xs e h

theorem allM_noOut' {α : Type} {f : α → Except Error Bool} (hf : ∀ x, NoOut (f x)) : ∀ xs : List α, NoOut (xs.allM f)
  | [] => by intro e h; simp [List.allM] at h; cases h
  | x :: xs => by
    intro e h
    simp only [List.allM] at h
    cases hx : f x with
    | error e' => rw [hx] at h; injection h with h; rw [← h]; exact hf x e' hx
    | ok b =>
      rw [hx] at h
      cases b
      · cases h
      · exact allM_noOut' hf xs e h

/-- バイト列の String がかかわる `==` は、呼び出しの印をつけた失敗を出さない（docs/decisions/2026-12-19-byte-strings.md）。 -/
theorem byteEqE_noOut (hp : Heap) (v w : Value) : NoOut (byteEqE hp v w) := by
  intro e h
  unfold byteEqE at h
  split at h
  · cases h
  · have key : ∀ (b : Prop) [Decidable b] (m : String),
        (if b then (Except.ok false : Except Error Bool) else .error (.outOfModel m)) = .error e → isOut e = false := by
      intro b _ m hh
      by_cases hb : b
      · rw [if_pos hb] at hh; cases hh
      · rw [if_neg hb] at hh; cases hh; rfl
    exact key _ _ h

/-- 中身で比べるキーを探す `hashLookupR` は、呼び出しの印をつけた失敗を出さない。 -/
theorem hashLookupR_noOut (hp : Heap) (fs : List (Value × Value)) (k : Value) : NoOut (hashLookupR hp fs k) := by
  unfold hashLookupR; noout_tac

/-- Struct をメンバーで比べる `==` も、呼び出しの印をつけた失敗を出さない（配列を要素で比べる場合も。Hash を組で比べる場合も）。 -/
theorem eqH_noOut (mode : IntMode) (hp : Heap) : ∀ n v w, NoOut (eqH mode hp n v w)
  | 0, _, _ => by intro e h; simp only [eqH] at h; cases h; rfl
  | n + 1, v, w => by
    intro e h
    simp only [eqH] at h
    split at h
    · split at h
      · exact byteEqE_noOut _ _ _ e h
      split at h
      · exact binEq_noOut hp v w e h
      cases hq : evalBinOp mode .eq _ _ with
      | error e' => rw [hq] at h; injection h with h; rw [← h]; exact evalBinOp_noOut _ _ _ _ e' hq
      | ok _ => rw [hq] at h; cases h
    split at h
    · cases h; rfl
    split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact allM_noOut (fun x => eqH_noOut mode hp n _ _) _ e h
      · split at h
        · split at h
          · cases h
          · split at h
            · split at h
              · exact allM_noOut' (fun x => eqH_noOut mode hp n _ _) _ e h
              · cases h
            · cases h; rfl
        · split at h
          · split at h
            · cases h
            · split at h
              · split at h
                · refine allM_noOut' (fun p => ?_) _ e h
                  split
                  · intro e' h'; cases h'; rfl
                  · split
                    · exact eqH_noOut mode hp n _ _
                    · intro e' h'; cases h'
                    · rename_i hq; intro e' h'; cases h'; exact hashLookupR_noOut _ _ _ _ hq
                · cases h
              · cases h; rfl
          · split at h
            · split at h
              · exact allM_noOut' (fun x => eqH_noOut mode hp n _ _) _ e h
              · exact objEq_noOut _ _ e h
            · split at h
              · cases h
              · split at h
                · cases h; rfl
                · exact objEq_noOut _ _ e h
    · cases hq : evalBinOp mode .eq v w with
      | error e' => rw [hq] at h; injection h with h; rw [← h]; exact evalBinOp_noOut _ _ _ _ e' hq
      | ok _ => rw [hq] at h; cases h

/-- 配列どうしの `-`（`arrDiffO`）は、新しい配列を作るか意味論の対象外で止まるだけ。 -/
theorem Good.arrDiffO {F : List Env} {a b : Nat} {st : St} (h : st.frames = F) : Good F (SpinelSem.arrDiffO a b st) := by
  unfold SpinelSem.arrDiffO
  split
  · split
    · exact Good.ok (st := { st with heap := _ }) h _
    · split
      · split
        · exact Good.err h (fun d v => ⟨by simp, by simp⟩)
        · exact Good.ok (st := { st with heap := _ }) h _
      · split
        · exact Good.ok (st := { st with heap := _ }) h _
        · exact Good.err h (fun d v => ⟨by simp, by simp⟩)
  · exact Good.err h (fun d v => ⟨by simp, by simp⟩)

/-- 配列どうしの `+`（`arrPlusO`）。 -/
theorem Good.arrPlusO {F : List Env} {a b : Nat} {st : St} (h : st.frames = F) : Good F (SpinelSem.arrPlusO a b st) := by
  unfold SpinelSem.arrPlusO
  split
  · exact Good.ok (st := { st with heap := _ }) h _
  · exact Good.err h (fun d v => ⟨by simp, by simp⟩)

/-- 配列と Integer の `*`（`arrTimesO`）。 -/
theorem Good.arrTimesO {F : List Env} {a : Nat} {n : Int} {st : St} {mode : IntMode} (h : st.frames = F) :
    Good F (SpinelSem.arrTimesO a n st mode) := by
  unfold SpinelSem.arrTimesO
  split
  · split
    · exact Good.err h (fun d v => by split <;> exact ⟨by simp [longArgErr], by simp [longArgErr]⟩)
    · split
      · split
        · exact Good.ok (st := { st with heap := _ }) h _
        · refine Good.err h (fun d v => ?_)
          have h' := isOut_timesHugeE mode "Array" ‹List Value›.length 1152921504606846975 n
          constructor <;> (intro he; rw [he] at h'; cases h')
      · exact Good.ok (st := { st with heap := _ }) h _
  · exact Good.err h (fun d v => ⟨by simp, by simp⟩)

/-- 配列と文字列の `*`（`arrTimesStrO`）。 -/
theorem Good.arrTimesStrO {F : List Env} {a : Nat} {t : String} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.arrTimesStrO a t st) := by
  unfold SpinelSem.arrTimesStrO
  split
  · exact Good.liftE h (by unfold arrJoin; noout_tac)
  · exact Good.err h (fun d v => ⟨by simp, by simp⟩)

/-- Hash の部分集合の比較（`hashLe`）は、呼び出しの印をつけた失敗を出さない。 -/
theorem hashLe_noOut (hp : Heap) (es fs : List (Value × Value)) : NoOut (hashLe hp es fs) := by
  unfold hashLe
  split
  · intro e h; cases h
  · refine allM_noOut' (fun p => ?_) _
    intro e h
    split at h
    · cases h; rfl
    · split at h
      · exact eqH_noOut _ _ _ _ _ e h
      · cases h
      · rename_i e0 h0; injection h with h; subst h; exact hashLookupR_noOut _ _ _ _ h0

/-- Hash どうしの `<=`・`<`・`>=`・`>`（`hashCmpO`）。 -/
theorem Good.hashCmpO {F : List Env} {op : BinOp} {a b : Nat} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.hashCmpO op a b st) := by
  unfold SpinelSem.hashCmpO
  split
  · refine Good.liftE h (fun e he => ?_)
    revert he
    split
    all_goals first
      | (intro he; cases hq : hashLe st.heap _ _ with
          | error e' => rw [hq] at he; injection he with he; rw [← he]; exact hashLe_noOut _ _ _ e' hq
          | ok _ => rw [hq] at he; cases he)
      | (split <;> intro he <;> first
          | (cases hq : hashLe st.heap _ _ with
              | error e' => rw [hq] at he; injection he with he; rw [← he]; exact hashLe_noOut _ _ _ e' hq
              | ok _ => rw [hq] at he; cases he)
          | cases he)
  · exact Good.err h (fun d v => ⟨by simp, by simp⟩)

theorem Good.mkBytesO {F : List Env} {e : StrEnc} {bs : List Nat} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.mkBytesO e bs st) := by
  unfold SpinelSem.mkBytesO
  split
  · exact Good.ok h _
  · exact Good.ok h _

/-- バイト列の String がかかわる二項演算（`byteBinO`）。 -/
theorem Good.byteBinO {F : List Env} {op : BinOp} {v w : Value} {st : St} (h : st.frames = F) {r : Outcome Value}
    (hr : SpinelSem.byteBinO op v w st = some r) : Good F r := by
  have hm : ∀ f : Bool → Value, NoOut ((byteEqE st.heap v w).map f) := fun f e he => by
    cases hq : byteEqE st.heap v w with
    | error e' => rw [hq] at he; cases he; exact byteEqE_noOut _ _ _ _ hq
    | ok _ => rw [hq] at he; cases he
  unfold SpinelSem.byteBinO at hr
  dsimp only at hr
  repeat' split at hr
  all_goals first
    | (cases hr; done)
    | (cases hr; first
        | exact Good.liftE h (hm _)
        | exact Good.mkBytesO h
        | exact Good.ok h _
        | exact Good.err h (fun _ _ => ⟨by simp [longArgErr], by simp [longArgErr]⟩))

theorem Good.strBinO {F : List Env} {mode : IntMode} {op : BinOp} {v w : Value} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.strBinO mode op v w st) := by
  unfold SpinelSem.strBinO
  split
  · exact Good.liftE h (evalBinOp_noOut _ _ _ _)
  · cases hr : SpinelSem.byteBinO op _ _ st with
    | none => exact Good.liftE h (evalBinOp_noOut _ _ _ _)
    | some r => exact Good.byteBinO h hr

theorem Good.timesNumO {F : List Env} {mode : IntMode} {c : String} {a : Nat} {w : Value} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.timesNumO mode c a w st) := by
  unfold SpinelSem.timesNumO
  split
  · split
    · exact Good.strBinO h
    · exact Good.arrTimesO h
  · rename_i e he
    refine Good.err h (fun d v => ?_)
    have h' := numToLongE_noOut w e he
    constructor <;> (intro hh; rw [hh] at h'; cases h')

/-- `byteConcat` の例外は、ブロックの外へ抜ける印ではない。 -/
theorem byteConcat_noOut : ∀ (r : List (StrEnc × List Nat)) e bs x, byteConcat e bs r = .error x →
    ∀ d v, x ≠ .brkOut d v ∧ x ≠ .retOut d v
  | [], e, bs, x, hx => by cases hx
  | p :: r, e, bs, x, hx => by
    simp only [byteConcat] at hx
    split at hx
    · exact byteConcat_noOut r _ _ _ hx
    · cases hx; exact fun _ _ => ⟨by simp, by simp⟩

/-- バイト列の String がかかわる連結（`byteJoinO`）。 -/
theorem Good.byteJoinO {F : List Env} {vs : List Value} {sep : Option Value} {err : Error} {st : St}
    (h : st.frames = F) (herr : ∀ d v, err ≠ .brkOut d v ∧ err ≠ .retOut d v) :
    Good F (SpinelSem.byteJoinO vs sep err st) := by
  unfold SpinelSem.byteJoinO
  dsimp only
  repeat' split
  all_goals first
    | exact Good.err h herr
    | exact Good.mkBytesO h
    | (rename_i hx; exact Good.err h (byteConcat_noOut _ _ _ _ hx))

/-- バイト列の String を含む式展開（`interpByteO`）。 -/
theorem Good.interpByteO {F : List Env} {vs : List Value} {err : Error} {st : St}
    (h : st.frames = F) (herr : ∀ d v, err ≠ .brkOut d v ∧ err ≠ .retOut d v) :
    Good F (SpinelSem.interpByteO vs err st) := by
  unfold SpinelSem.interpByteO
  dsimp only
  repeat' split
  all_goals first
    | exact Good.err h herr
    | exact Good.mkBytesO h
    | (rename_i hx; exact Good.err h (byteConcat_noOut _ _ _ _ hx))

theorem Good.strModArrO {F : List Env} {t : String} {b : Nat} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.strModArrO t b st) := by
  unfold SpinelSem.strModArrO
  split
  · exact Good.liftE h (formatE_noOut _ _)
  · exact Good.err h (fun _ _ => ⟨by simp, by simp⟩)

theorem Good.binopO {F : List Env} {mode : IntMode} {op : BinOp} {v w : Value} {st : St} (h : st.frames = F) :
    Good F (SpinelSem.binopO mode op v w st) := by
  unfold SpinelSem.binopO
  repeat' split
  all_goals first
    | exact Good.arrDiffO h
    | exact Good.strModArrO h
    | exact Good.hashCmpO h
    | exact Good.arrPlusO h
    | exact Good.arrTimesO h
    | exact Good.arrTimesStrO h
    | exact Good.liftE h (evalBinOp_noOut _ _ _ _)
    | exact Good.strBinO h
    | exact Good.timesNumO h
    | exact Good.liftE h (fun e he => by
        cases hq : eqH mode st.heap (st.heap.length + 1) _ _ with
        | error e' => rw [hq] at he; injection he with he; rw [← he]; exact eqH_noOut _ _ _ _ _ e' hq
        | ok _ => rw [hq] at he; cases he)

mutual
/-- ブロックの本体として、BlockRunOk を確かめた式の範囲: リテラル・変数・代入・演算・`if`・並び・`&&`・`||`・`!`・
`puts`・式展開と、`next`・`break`・`return`。 -/
def tame : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ => true
  | .assign _ e | .neg e | .notOp e | .next e | .brk e | .ret e => tame e
  | .binop _ a b | .seq a b | .andOp a b | .orOp a b => tame a && tame b
  | .ite c t e => tame c && tame t && tame e
  | .puts args | .interp args => tameList args
  | _ => false

def tameList : List Expr → Bool
  | [] => true
  | a :: as => tame a && tameList as
end

section Tame
variable {mode : IntMode} {ms : Methods}

theorem putsO_frames (vs : List Value) (st : St) : Good st.frames (putsO vs st) := by
  unfold putsO
  split
  · split
    · exact Good.ok rfl _
    · exact Good.err rfl (fun _ _ => ⟨by simp, by simp⟩)
  · exact Good.ok rfl _

theorem interpO_frames (vs : List Value) (st : St) : Good st.frames (interpO vs st) := by
  unfold interpO
  split
  · exact Good.interpByteO rfl (fun _ _ => ⟨by simp, by simp⟩)
  · split
    · split
      · exact Good.ok rfl _
      · exact Good.err rfl (fun _ _ => ⟨by simp, by simp⟩)
    · exact Good.ok rfl _

theorem tame_good : ∀ G,
    (∀ e st blk, tame e = true → Good st.frames (eval mode ms G e st blk)) ∧
    (∀ as st blk, tameList as = true → Good st.frames (evalArgs mode ms G as st blk))
  | 0 => ⟨fun _ st _ _ => Good.err rfl (fun _ _ => ⟨by simp, by simp⟩),
      fun _ st _ _ => Good.err rfl (fun _ _ => ⟨by simp, by simp⟩)⟩
  | G + 1 => by
    obtain ⟨ih, iha⟩ := tame_good G
    refine ⟨fun e st blk h => ?_, fun as st blk h => ?_⟩
    · cases e with
      | int _ => exact Good.ok rfl _
      | bool _ => exact Good.ok rfl _
      | nil => exact Good.ok rfl _
      | var _ => rw [eval_var_succ]; exact Good.ok rfl _
      | str _ => simp only [eval]; exact Good.liftE rfl (evalStr_noOut _)
      | assign x e =>
        rw [eval_assign]; exact (ih e st blk h).bindO (fun _ s hs => Good.ok hs _)
      | neg e =>
        rw [eval_neg]; exact (ih e st blk h).bindO (fun v s hs => negO_good hs _ v)
      | notOp e =>
        rw [eval_notOp]; exact (ih e st blk h).bindO (fun _ s hs => Good.ok hs _)
      | next e =>
        rw [eval_next]; exact (ih e st blk h).bindO (fun _ s hs => Good.err hs (fun _ _ => ⟨by simp, by simp⟩))
      | brk e =>
        rw [eval_brk]; exact (ih e st blk h).bindO (fun _ s hs => Good.err hs (fun _ _ => ⟨by simp, by simp⟩))
      | ret e =>
        rw [eval_ret]; exact (ih e st blk h).bindO (fun _ s hs => Good.err hs (fun _ _ => ⟨by simp, by simp⟩))
      | binop op a b =>
        simp only [tame, Bool.and_eq_true] at h
        rw [eval_binop]
        exact (ih a st blk h.1).bindO (fun _ s hs => by
          rw [← hs]; exact (ih b s blk h.2).bindO (fun _ s' hs' => Good.binopO hs'))
      | seq a b =>
        simp only [tame, Bool.and_eq_true] at h
        rw [eval_seq]
        exact (ih a st blk h.1).bindO (fun _ s hs => hs ▸ ih b s blk h.2)
      | andOp a b =>
        simp only [tame, Bool.and_eq_true] at h
        rw [eval_andOp]
        refine (ih a st blk h.1).bindO (fun va s hs => ?_)
        split
        · exact hs ▸ ih b s blk h.2
        · exact Good.ok hs _
      | orOp a b =>
        simp only [tame, Bool.and_eq_true] at h
        rw [eval_orOp]
        refine (ih a st blk h.1).bindO (fun va s hs => ?_)
        split
        · exact Good.ok hs _
        · exact hs ▸ ih b s blk h.2
      | ite c t e =>
        simp only [tame, Bool.and_eq_true] at h
        rw [eval_ite]
        refine (ih c st blk h.1.1).bindO (fun vc s hs => ?_)
        split
        · exact hs ▸ ih t s blk h.1.2
        · exact hs ▸ ih e s blk h.2
      | puts args =>
        rw [eval_puts]
        exact (iha args st blk h).bindO (fun vs s hs => hs ▸ putsO_frames vs s)
      | interp args =>
        rw [eval_interp]
        exact (iha args st blk h).bindO (fun vs s hs => hs ▸ interpO_frames vs s)
      | _ => simp [tame] at h
    · cases as with
      | nil => rw [evalArgs_nil_succ]; exact Good.ok rfl _
      | cons a as =>
        simp only [tameList, Bool.and_eq_true] at h
        rw [evalArgs_cons]
        exact (ih a st blk h.1).bindO (fun _ s hs => by
          rw [← hs]; exact (iha as s blk h.2).bindO (fun _ s' hs' => Good.ok hs' _))

theorem blockRunOk_of_tame {body : Expr} (h : tame body = true) (G : Nat) (blk : Option Blk) (F : List Env) :
    BlockRunOk F (fun s => eval mode ms G body s blk) := by
  intro s hs
  have hg := (tame_good (mode := mode) (ms := ms) G).1 body s blk h
  rw [hs] at hg
  refine ⟨fun v s' he => ?_, fun v s' he => ?_, fun v s' he => ?_, fun d v s' he => ?_, fun d v s' he => ?_,
    fun c m r s' he => ?_⟩
  all_goals (simp only at he; rw [he] at hg)
  · exact hg.1
  · exact hg.1
  · exact hg.1
  · exact absurd rfl ((hg.2 d v).1)
  · exact absurd rfl ((hg.2 d v).2)
  · exact hg.1

end Tame

end SpinelSem.BlockRun
