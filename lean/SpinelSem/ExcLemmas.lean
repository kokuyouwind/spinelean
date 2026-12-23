import SpinelSem.SymConstLemmas

/-!
# is_a?・raise・rescue・ensure・既定引数を使う仕様の証明の補題

docs/decisions/2026-12-02-raise-rescue-defaults.md。よく使うものは `rubym` の simp の集合にも入れる。
-/

namespace SpinelSem

variable {c : Ctx} {st : St} {m : IntMode}

/-! ## is_a? -/

theorem isAM_run (cls : String) (v : Value) : isAM cls v c st = (.ok (.bool (isAVH st.heap v cls)), st) := rfl

/-- 組み込みのクラスへの `is_a?` はヒープ（継承の印）によらない。 -/
@[simp] theorem isAVH_reserved (h : Heap) (v : Value) {cls : String} (hc : reservedClassNames.contains cls = true)
    (hs : (cls = "Struct" || cls = "Enumerable" || cls = "Data" || cls = "Comparable") = false := by decide) :
    isAVH h v cls = isAV v cls := by
  simp only [isAVH, hc, hs, Bool.not_false, Bool.and_self, ite_true]

/-- `is_a?(Integer)` はヒープによらない。 -/
@[simp] theorem isAVH_Integer (h : Heap) (v : Value) : isAVH h v "Integer" = isAV v "Integer" :=
  isAVH_reserved h v (by decide)

@[simp] theorem isAV_int_Integer (n : Int) : isAV (.int n) "Integer" = true := rfl
@[simp] theorem isAV_float_Integer (f : Float.Model) : isAV (.float f) "Integer" = false := rfl
@[simp] theorem isAV_str_Integer (s : String) : isAV (.str s) "Integer" = false := rfl
@[simp] theorem isAV_nil_Integer : isAV .nil "Integer" = false := rfl

/-! ## raise -/

theorem raiseCM_str (cls msg : String) : raiseCM cls (.str msg) c st = (.error (.exc cls msg), st) := rfl
theorem raiseVM_str (msg : String) : raiseVM (.str msg) c st = (.error (.exc "RuntimeError" msg), st) := rfl
theorem raiseVM_exc (cls msg : String) (rv : Value) : raiseVM (.exc cls msg rv) c st = (.error (.exc cls msg rv), st) := rfl

/-! ## rescue・ensure -/

/-- 本体が正常に終われば、rescue の節は実行しない。 -/
theorem rescueM_ok {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {v : Value} {s : St}
    (h : body c st = (.ok v, s)) : rescueM body arms hs c st = (.ok v, s) := by
  simp [rescueM, rescueO, h]

/-- 本体が例外 `cls` で止まり、どの節も捕まえなければ、同じ例外で止まる。 -/
theorem rescueM_uncaught {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {cls msg : String} {rv : Value} {s : St}
    (h : body c st = (.error (.exc cls msg rv), s)) (hn : rescueSelect s.heap cls arms = none) :
    rescueM body arms hs c st = (.error (.exc cls msg rv), s) := by
  simp [rescueM, rescueO, h, hn]

/-- `rescueO` は例外の種類を先に見るので、前提の並びを入れ替える。 -/
theorem overflow_perm_eq {a b d : Prop} (h : (a ∧ b ∧ d) = False) : (b ∧ d ∧ a) = False :=
  eq_false fun ⟨hb, hd, ha⟩ => h ▸ ⟨ha, hb, hd⟩

/-- 本体が例外 `cls` で止まり、`i` 番目の節（変数なし）が捕まえるなら、その節の本体を実行する
（Spinel モードの整数のオーバーフローを除く）。 -/
theorem rescueM_caught {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {cls msg : String} {rv : Value} {s : St}
    {i : Nat} (h : body c st = (.error (.exc cls msg rv), s)) (hsel : rescueSelect s.heap cls arms = some (i, none))
    (hov : ¬ (c.mode = .spinel ∧ cls = "RangeError" ∧ msg.startsWith "integer overflow")) :
    rescueM body arms hs c st = pickM hs i c s := by
  simp only [rescueM, rescueO, h, hsel, ite_eq_right_of_eq_false _ _ (overflow_perm_eq (eq_false hov))]

/-- `rescue => e` の節が捕まえるなら、ローカル変数 `e` に例外を入れてから、その節の本体を実行する。 -/
theorem rescueM_caught_var {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {cls msg x : String} {rv : Value}
    {s : St} {i : Nat} (h : body c st = (.error (.exc cls msg rv), s)) (hsel : rescueSelect s.heap cls arms = some (i, some (.var x)))
    (hov : ¬ (c.mode = .spinel ∧ cls = "RangeError" ∧ msg.startsWith "integer overflow")) :
    rescueM body arms hs c st = pickM hs i c { s with env := s.env.set x (.exc cls msg rv) } := by
  simp only [rescueM, rescueO, h, hsel, ite_eq_right_of_eq_false _ _ (overflow_perm_eq (eq_false hov)), mtargetO, bindO]

/-- 本体が正常に終われば、ensure の本体を実行し、本体の値を返す。 -/
theorem ensureM_ok {body e : RubyM Value} {v w : Value} {s s' : St}
    (h : body c st = (.ok v, s)) (he : e c s = (.ok w, s')) : ensureM body e c st = (.ok v, s') := by
  simp [ensureM, ensureO, h, he]

/-- 本体が Ruby の例外で止まれば、ensure の本体を実行してから、同じ例外で止まる。 -/
theorem ensureM_exc {body e : RubyM Value} {cls msg : String} {rv : Value} {w : Value} {s s' : St}
    (h : body c st = (.error (.exc cls msg rv), s)) (he : e c s = (.ok w, s')) :
    ensureM body e c st = (.error (.exc cls msg rv), s') := by
  simp [ensureM, ensureO, h, he, Error.stops]

/-! ## Integer の符号を変える `-x` -/

theorem negM_run {a : Int} (h : Fits c.mode (-a)) : neg (.int a) c st = (.ok (.int (-a)), st) := by
  simp [neg, evalNeg, checkArgs_of_fits h, liftE]

attribute [rubym] isAM_run raiseCM_str raiseVM_str raiseVM_exc

end SpinelSem
