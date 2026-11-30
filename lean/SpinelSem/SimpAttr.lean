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
