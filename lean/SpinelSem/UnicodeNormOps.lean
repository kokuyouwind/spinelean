import SpinelSem.UnicodeNormData

/-!
# Unicode の正規化と、ASCII でない文字列の書記素

docs/decisions/2026-12-22-unicode-normalize.md。`UnicodeNormData.lean`（CRuby 4.0.4 から作った表）を読んで、`unicode_normalize`
（NFC・NFD・NFKC・NFKD）と `grapheme_clusters` に使う。文字は番号（`Nat`）で扱う。

- 正規化: Unicode の規則（UAX #15）のとおり、分解して、結合文字を結合クラスの順に並べ替えて、合成する。並べ替えの切り方だけ CRuby に
  合わせる（`ucDecompose`）
- 書記素: UAX #29 の規則（CRuby は Onigmo の `\X`）。隣どうしの文字の分類と、そこまでに見た並びで、間で切るかを決める
-/

namespace SpinelSem

open UnicodeNormData

/-- 範囲の表 `(lo, hi, 値)` を引く。ない番号は 0。 -/
def ucRangeVal (t : List (Nat × Nat × Nat)) (n : Nat) : Nat :=
  ((t.find? fun (_, hi, _) => n ≤ hi).map fun (lo, _, v) => if lo ≤ n then v else 0).getD 0

/-- 結合クラス（Canonical_Combining_Class）。結合文字でなければ 0。 -/
def ucCcc (n : Nat) : Nat := ucRangeVal cccRanges n

/-- 1文字の正準分解。ハングルの音節（U+AC00〜U+D7A3）は番号の計算で字母に分ける。 -/
def ucCanon (n : Nat) : List Nat :=
  if 0xAC00 ≤ n ∧ n < 0xAC00 + 11172 then
    let s := n - 0xAC00
    [0x1100 + s / 588, 0x1161 + s % 588 / 28] ++ (if s % 28 = 0 then [] else [0x11A7 + s % 28])
  else (canonTable.lookup n).getD [n]

/-- 1文字の互換分解（正準分解は `ucCanon` で続けて行う）。 -/
def ucCompat (n : Nat) : List Nat := (compatTable.lookup n).getD [n]

/-- 結合クラスつきの文字 `c` を、並べ替えの済んだ並びの前に足す: 0 でなく `c` より小さいクラスの文字の後ろに入れる。
クラスが同じ文字は元の順のまま。 -/
def ucInsert (c : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [c]
  | d :: ds => if 0 < d.2 ∧ d.2 < c.2 then d :: ucInsert c ds else c :: d :: ds

/-- 結合文字を結合クラスの順に並べ替える（Canonical Ordering Algorithm。クラス 0 の文字は動かず、越えない）。 -/
def ucReorder (ns : List Nat) : List Nat := ((ns.map fun n => (n, ucCcc n)).foldr ucInsert []).map (·.1)

/-- 結合クラスが 0 の文字の前で切る（先頭の部分は結合文字だけのことがある）。 -/
def ucSegments : List Nat → List (List Nat)
  | [] => []
  | c :: cs =>
    match ucSegments cs with
    | [] => [[c]]
    | (d :: ds) :: r => if ucCcc d = 0 then [c] :: (d :: ds) :: r else (c :: d :: ds) :: r
    | [] :: r => [c] :: r

/-- 正準分解と並べ替え（NFD）。CRuby は、分解する前の文字の結合クラスが 0 の文字ごとに切り、切った部分の中だけで並べ替える。
Unicode の規則は文字列全体で並べ替えるので、クラス 0 なのに分解の先頭が結合文字になる U+0F73・U+0F75・U+0F81（チベット文字の母音）が
ほかの結合文字の後ろにあると、CRuby の結果は Unicode の規則と違う（意味論は CRuby に合わせる。Spinel も同じ）。 -/
def ucDecompose (ns : List Nat) : List Nat := (ucSegments ns).flatMap fun seg => ucReorder (seg.flatMap ucCanon)

/-- 2文字の合成。ハングルは番号の計算で、ほかは表で決まる。 -/
def ucPair (a b : Nat) : Option Nat :=
  if 0x1100 ≤ a ∧ a ≤ 0x1112 ∧ 0x1161 ≤ b ∧ b ≤ 0x1175 then some (0xAC00 + ((a - 0x1100) * 21 + (b - 0x1161)) * 28)
  else if 0xAC00 ≤ a ∧ a ≤ 0xD7A3 ∧ (a - 0xAC00) % 28 = 0 ∧ 0x11A8 ≤ b ∧ b ≤ 0x11C2 then some (a + (b - 0x11A7))
  else (compTable.find? fun (x, y, _) => x = a && y = b).map (·.2.2)

/-- 合成の途中: いまの基底の文字 `s`、それに続く合成できなかった結合文字（逆順）`acc` と、その最後のクラス `last`。
間の結合文字にさえぎられていない文字を基底に合成する。 -/
def ucComposeGo (s : Nat) (acc : List Nat) (last : Nat) : List Nat → List Nat
  | [] => s :: acc.reverse
  | c :: cs =>
    let k := ucCcc c
    match (if acc.isEmpty || last < k then ucPair s c else none) with
    | some d => ucComposeGo d acc last cs
    | none =>
      if k = 0 then s :: acc.reverse ++ ucComposeGo c [] 0 cs
      else ucComposeGo s (c :: acc) k cs

/-- 合成（NFC・NFKC の最後の段）。 -/
def ucCompose : List Nat → List Nat
  | [] => []
  | c :: cs => ucComposeGo c [] 0 cs

/-- 正規化の形。 -/
inductive NormForm where
  | nfc | nfd | nfkc | nfkd
  deriving DecidableEq, Repr

/-- `unicode_normalize(:nfc)` などの引数の名前。 -/
def NormForm.ofName? : String → Option NormForm
  | "nfc" => some .nfc
  | "nfd" => some .nfd
  | "nfkc" => some .nfkc
  | "nfkd" => some .nfkd
  | _ => none

/-- 文字の番号の並びの正規化。 -/
def ucNormalize (f : NormForm) (ns : List Nat) : List Nat :=
  match f with
  | .nfd => ucDecompose ns
  | .nfkd => ucDecompose (ns.flatMap ucCompat)
  | .nfc => ucCompose (ucDecompose ns)
  | .nfkc => ucCompose (ucDecompose (ns.flatMap ucCompat))

/-- 文字列の正規化。 -/
def strNormalize (f : NormForm) (s : String) : String :=
  String.ofList ((ucNormalize f (s.toList.map Char.toNat)).map Char.ofNat)

/-! ## 書記素 -/

/-- 書記素の分類: 1 Control、2 CR、3 LF、4 Extend、5 ZWJ、6 SpacingMark、7 Prepend、8 地域記号、9 L、10 V、11 T、12 絵文字
（Extended_Pictographic）、13 LV、14 LVT（ハングルの音節）、15 インドの文字の連結子（InCB=Linker の Extend）、16 その子音
（InCB=Consonant）、17 U+200C（連結を切る Extend）、0 そのほか。 -/
def gcClass (n : Nat) : Nat :=
  if 0xAC00 ≤ n ∧ n ≤ 0xD7A3 then (if (n - 0xAC00) % 28 = 0 then 13 else 14) else ucRangeVal gcRanges n

/-- 書記素の途中の状態: 前の文字の分類、そこまでに地域記号が奇数個続くか、「絵文字 Extend*」の続きか、「絵文字 Extend* ZWJ」の続きか、
インドの文字の子音の続き（Extend・ZWJ・連結子だけ）か、その間に連結子があったか。 -/
structure GcState where
  prev : Nat
  ri : Bool
  epic : Bool
  pic : Bool
  cons : Bool
  link : Bool

/-- 状態 `st` の次に分類 `q` の文字が来たときの状態。 -/
def GcState.next (st : GcState) (q : Nat) : GcState :=
  { prev := q
    ri := q == 8 && !(st.prev == 8 && st.ri)
    epic := q == 12 || ((q == 4 || q == 15 || q == 17) && st.epic)
    pic := q == 5 && st.epic
    cons := q == 16 || ((q == 4 || q == 5 || q == 15) && st.cons)
    link := (q == 15 && st.cons) || ((q == 4 || q == 5) && st.link) }

/-- 状態 `st` と次の文字（分類 `q`）の間で切らないか（UAX #29 の GB3〜GB13）。 -/
def GcState.joins (st : GcState) (q : Nat) : Bool :=
  let p := st.prev
  if p == 2 then q == 3
  else if p == 1 || p == 3 || q == 1 || q == 2 || q == 3 then false
  else (p == 9 && (q == 9 || q == 10 || q == 13 || q == 14)) || ((p == 13 || p == 10) && (q == 10 || q == 11)) ||
    ((p == 14 || p == 11) && q == 11) || q == 4 || q == 15 || q == 17 || q == 5 || q == 6 || p == 7 ||
    (st.link && q == 16) || (st.pic && q == 12) || (p == 8 && q == 8 && st.ri)

/-- 状態 `st`、いまの書記素（逆順）`cur` の続きを分ける。 -/
def ucGraphemesGo (st : GcState) (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | c :: cs =>
    let q := gcClass c.toNat
    if st.joins q then ucGraphemesGo (st.next q) (c :: cur) cs
    else cur.reverse :: ucGraphemesGo (st.next q) [c] cs

/-- 文字の並びを書記素に分ける。 -/
def ucGraphemes : List Char → List (List Char)
  | [] => []
  | c :: cs => ucGraphemesGo (GcState.next ⟨0, false, false, false, false, false⟩ (gcClass c.toNat)) [c] cs

end SpinelSem
