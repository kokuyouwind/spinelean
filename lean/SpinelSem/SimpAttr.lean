import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# 仕様の証明でよく使う simp の集合 `rubym`（BalasRuby 段階2）

`FromRuby/*.lean` の読める Lean のコード（`Code.«m»`）を、状態を渡して1歩ずつ計算するための書き換えの集合。
中身は `RubyMLemmas.lean`（段階1の基本の操作）と `StringLemmas.lean`（段階2の String）で `attribute [rubym]` として登録する。

使い方: `simp only [rubym, Code.«m», ...]`。整数リテラルや二項演算の「範囲に収まる」条件（`Fits`）は、
値が数字そのものなら `rubym` が自分で示す。式のときは `lit_run h` のように仮定を渡す。

`register_simp_attr` は登録したファイルの中では使えないので、このファイルだけを分けている。
-/

register_simp_attr rubym

/-- 生成した読める Lean のコード（`FromRuby/*.lean` の `Code.«m»`）と翻訳 `denote` の一致（`Code.«m_eq»`）を示すときに展開するものの集合。
中身は `RubyM.lean` で登録する（`denote`・`denoteArgs`・`denoteList` とモナドの法則）。生成物の証明はどのメソッドでも同じ集合を使うので、
メソッドごとに使わない補題が出る。名前を1つずつ並べると「使っていない simp の引数」の警告になるため、集合にしている。 -/
register_simp_attr denote_unfold
