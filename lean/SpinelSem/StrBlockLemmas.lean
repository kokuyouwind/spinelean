import SpinelSem.BlockBuiltinLemmas
import SpinelSem.StringLemmas

/-!
# ブロックをとる String のメソッドの補題

docs/decisions/2026-12-12-string-blocks.md。書き換えのない String の `each_byte`・`each_line`・`gsub` のブロックつきの呼び出しを
決まった並びの繰り返し（`strItemsO`・`strGsubBlkO`）に当てた形と、仕様に使う性質（ブロックが同じ文字列を返す `gsub` は、
その文字列を置き換えに渡した `gsub(t, r)` と同じ）。
-/

namespace SpinelSem

/-! ## 決まった並びの繰り返し -/

/-- 決まった並び `ys` を渡す繰り返し: i 回目のブロックが状態 `S i` で `ys[i]` を受け取り、値 `R i` と状態 `S (i + 1)` で
成功するなら、`ys` を渡し終えて状態 `S ys.length` になる。 -/
theorem blockLoop_items {blk : List Value → St → Outcome Value} {ys : List Value} (S : Nat → St) (R : Nat → Value)
    (hstep : ∀ i (h : i < ys.length), blk [ys[i]] (S i) = (.ok (R i), S (i + 1))) :
    ∀ k i, ys.length - i < k → i ≤ ys.length →
      blockLoop blk (itemNext ys) i k (S i) = (.ok ((List.range' i (ys.length - i)).map R), S ys.length) := by
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hk hi
    by_cases hlt : i < ys.length
    · have hn : ys.length - i = (ys.length - (i + 1)) + 1 := by omega
      rw [hn, List.range'_succ]
      simp [blockLoop, itemNext, List.getElem?_eq_getElem hlt, hstep i hlt, ih (i + 1) (by omega) (by omega)]
    · have hi' : i = ys.length := by omega
      subst hi'
      simp [blockLoop, itemNext]

/-- `strItemsO`: 上の繰り返しで、受け手 `v` を返す（並びの長さが上限より小さいこと）。 -/
theorem strItemsO_run {blk : List Value → St → Outcome Value} {bound : Nat} {v : Value} {f : String} {ys : List Value}
    (S : Nat → St) (R : Nat → Value)
    (hstep : ∀ i (h : i < ys.length), blk [ys[i]] (S i) = (.ok (R i), S (i + 1))) (hb : ys.length < bound) :
    strItemsO blk bound v f (some ys) (S 0) = (.ok v, S ys.length) := by
  simp [strItemsO, blockLoop_items S R hstep bound 0 (by omega) (by omega)]

/-! ## 書き換えのない String のブロックつきの呼び出し -/

section Send
variable {mode : IntMode} {blk : List Value → St → Outcome Value} {bound : Nat} {st : St}

theorem blockSendO_str_each_byte (s : String) :
    blockSendO mode blk bound (.str s) "each_byte" [] st =
      strItemsO blk bound (.str s) "each_byte" (strBlockItems s "each_byte" []) st := rfl

theorem blockSendO_str_each_line (s : String) :
    blockSendO mode blk bound (.str s) "each_line" [] st =
      strItemsO blk bound (.str s) "each_line" (strBlockItems s "each_line" []) st := rfl

theorem blockSendO_str_gsub (s t : String) :
    blockSendO mode blk bound (.str s) "gsub" [.str t] st = strGsubBlkO blk bound true s t st := rfl

end Send

/-! ## UTF-8 のバイト（docs/decisions/2026-12-17-utf8-mutable.md） -/

/-- 番号が 128 より小さい文字の UTF-8 は、その番号の1バイト。 -/
theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat < 128) :
    (String.utf8EncodeChar c).map (·.toNat) = [c.toNat] := by
  have h' : c.val.toNat ≤ 0x7f := by
    have : c.toNat = c.val.toNat := rfl
    omega
  simp only [String.utf8EncodeChar, h', ite_true, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  show (UInt8.ofNat c.val.toNat).toNat = c.toNat
  simp only [UInt8.toNat_ofNat']
  show c.val.toNat % 2 ^ 8 = c.val.toNat
  omega

theorem utf8Encode_ascii : ∀ (l : List Char), l.all (·.toNat < 128) = true →
    l.utf8Encode.data.toList.map (·.toNat) = l.map Char.toNat
  | [], _ => by simp
  | c :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.toList_data_append, List.toList_data_toByteArray,
      List.map_append, utf8Encode_ascii l h.2, utf8EncodeChar_ascii h.1]
    rfl

/-- ASCII の文字列の UTF-8 のバイトは、文字の番号の並び。 -/
theorem strBytes_ascii {s : String} (h : isAscii s = true) : strBytes s = s.toList.map Char.toNat := by
  rw [strBytes, String.toUTF8, ← String.utf8Encode_toList]
  exact utf8Encode_ascii _ h

theorem strByteVals_ascii {s : String} (h : isAscii s = true) :
    strByteVals s = s.toList.map (fun c => .int c.toNat) := by
  simp [strByteVals, strBytes_ascii h]

theorem strBlockItems_each_byte_utf8 (s : String) : strBlockItems s "each_byte" [] = some (strByteVals s) := by
  simp [strBlockItems]

/-- `strBlockItems_each_byte_utf8` の ASCII の文字列の場合。 -/
theorem strBlockItems_each_byte {s : String} (h : isAscii s = true) :
    strBlockItems s "each_byte" [] = some (s.toList.map (fun c => .int c.toNat)) := by
  rw [strBlockItems_each_byte_utf8, strByteVals_ascii h]

theorem strBlockItems_each_codepoint (s : String) :
    strBlockItems s "each_codepoint" [] = some (s.toList.map (fun c => .int c.toNat)) := by
  simp [strBlockItems]

theorem strBlockItems_each_line_utf8 (s : String) :
    strBlockItems s "each_line" [] = some ((charsLines s.toList).map (fun l => .str (String.ofList l))) := by
  simp [strBlockItems, strLinesArg]

/-- `strBlockItems_each_line_utf8` の ASCII の文字列の場合。 -/
theorem strBlockItems_each_line {s : String} (_h : isAscii s = true) :
    strBlockItems s "each_line" [] = some ((charsLines s.toList).map (fun l => .str (String.ofList l))) :=
  strBlockItems_each_line_utf8 s

theorem strBlockItems_scan_utf8 (s t : String) :
    strBlockItems s "scan" [.str t] = some ((charsScan t.toList s.toList).map (.str ∘ String.ofList)) := by
  simp [strBlockItems]

/-! ## gsub のブロック -/

/-- 文字列だけのブロックの値は、そのまま文字列になる。 -/
theorem blockStrsO_strs (ts : List String) (st : St) : blockStrsO (ts.map .str) st = (.ok ts, st) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, blockStrsO, interpO, List.any_cons, List.any_nil, Value.isObj, Bool.or_false,
      Bool.false_eq_true, ite_false, bindO_ok, ih]
    simp [interpStr, Value.toS]

/-- 部分の間にみな同じ `r` を入れてつなぐのは、`r` を区切りにしてつなぐのと同じ。 -/
theorem interleave_replicate (r : List Char) :
    ∀ ps : List (List Char), interleave ps (List.replicate (ps.length - 1) r) = r.intercalate ps
  | [] => rfl
  | [p] => by simp [interleave]
  | p :: q :: qs => by
    have ih := interleave_replicate r (q :: qs)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [List.replicate_succ, show interleave (p :: q :: qs) (r :: List.replicate (qs.length) r) =
      p ++ r ++ interleave (q :: qs) (List.replicate qs.length r) from rfl, ih, List.intercalate_cons_cons]

/-- 空の t の `gsub`: 各文字の前後に同じ `r` を入れる。 -/
theorem interleave_chars (r : List Char) :
    ∀ cs : List Char, interleave (cs.map (fun c => [c]) ++ [[]]) (List.replicate cs.length r) = cs.flatMap (· :: r)
  | [] => rfl
  | c :: cs => by
    have ih := interleave_chars r cs
    have hne : cs.map (fun c => [c]) ++ [[]] ≠ [] := by simp
    obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
    rw [hq] at ih
    simp only [List.map_cons, List.cons_append, hq, List.length_cons, List.replicate_succ]
    rw [show interleave ([c] :: q :: qs) (r :: List.replicate cs.length r) =
      [c] ++ r ++ interleave (q :: qs) (List.replicate cs.length r) from rfl, ih]
    simp

/-- 同じ `r` を入れる `gsub` のブロックの結果は、`gsub(t, r)`（`charsGsub`）と同じ。 -/
theorem interleave_gsubPieces (t r cs : List Char) :
    interleave (gsubPieces t cs) (List.replicate ((gsubPieces t cs).length - 1) r) = charsGsub t r cs := by
  by_cases ht : t = []
  · subst ht
    have hne : cs.map (fun c => [c]) ++ [[]] ≠ [] := by simp
    obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
    have hlen : (cs.map (fun c => [c]) ++ [[]]).length = cs.length + 1 := by simp
    simp only [gsubPieces, charsGsub, ite_true, List.length_cons, Nat.add_sub_cancel]
    rw [hlen, List.replicate_succ, hq, show interleave ([] :: q :: qs) (r :: List.replicate cs.length r) =
      [] ++ r ++ interleave (q :: qs) (List.replicate cs.length r) from rfl, ← hq, interleave_chars]
    simp
  · simp only [gsubPieces, charsGsub, ht, ite_false]
    exact interleave_replicate r _

/-- `s.gsub(t) { ... }` で、ブロックが状態を変えずにいつも `r` を返すなら、`gsub(t, r)` の結果（ブロックを呼ぶ回数が上限より
小さいこと）。`s`・`t` は ASCII でない文字を含んでもよい（docs/decisions/2026-12-17-utf8-args.md）。 -/
theorem strGsubBlkO_const_utf8 {blk : List Value → St → Outcome Value} {bound : Nat} {s t r : String} {st : St}
    (hblk : blk [.str t] st = (.ok (.str r), st))
    (hb : (gsubPieces t.toList s.toList).length - 1 < bound) :
    strGsubBlkO blk bound true s t st = (.ok (.str (String.ofList (charsGsub t.toList r.toList s.toList))), st) := by
  have hblk' : strOfBlk blk [.str t] st = (.ok (.str r), st) := by
    simp [strOfBlk, hblk, bindO, interpStr, Value.toS]
  have hloop := blockLoop_items (blk := strOfBlk blk) (ys := List.replicate ((gsubPieces t.toList s.toList).length - 1) (.str t))
    (fun _ => st) (fun _ => .str r) (fun i h => by simp only [List.getElem_replicate]; exact hblk') bound 0
    (by simpa using hb) (by omega)
  have hmap : (List.range' 0 ((gsubPieces t.toList s.toList).length - 1)).map (fun _ => Value.str r) =
      (List.replicate ((gsubPieces t.toList s.toList).length - 1) r).map .str := by
    simp [List.map_const']
  simp only [List.length_replicate, Nat.sub_zero, hmap] at hloop
  simp only [strGsubBlkO, gsubRunO, strGsubPlan, Bool.true_or, ite_true, hloop, catchBrkO_ok]
  rw [blockStrsO_strs, bindO_ok, List.map_replicate, interleave_gsubPieces, strRetO]

/-- `strGsubBlkO_const_utf8` の ASCII の文字列の場合（`strGsubBlkO_const_utf8` の系）。 -/
theorem strGsubBlkO_const {blk : List Value → St → Outcome Value} {bound : Nat} {s t r : String} {st : St}
    (_hs : isAscii s = true) (_ht : isAscii t = true) (hblk : blk [.str t] st = (.ok (.str r), st))
    (hb : (gsubPieces t.toList s.toList).length - 1 < bound) :
    strGsubBlkO blk bound true s t st = (.ok (.str (String.ofList (charsGsub t.toList r.toList s.toList))), st) :=
  strGsubBlkO_const_utf8 hblk hb

end SpinelSem
