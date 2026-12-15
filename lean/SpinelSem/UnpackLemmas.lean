import SpinelSem.UnpackOps

/-!
# `String#unpack` の書式の読み取りの補題

docs/decisions/2026-12-15-string-unpack.md。`unpackRun`（CRuby の `pack_unpack_internal` の写し）の例。
バイトは `"hello"` = `[104, 101, 108, 108, 111]`、書式の文字は番号で書く（`C` = 67、`*` = 42 など）。
-/

namespace SpinelSem

/-- 1バイトの符号なしの整数は、そのバイトの値。 -/
theorem unpackInt_one (b : Nat) : unpackInt [b] false false = b := by
  simp [unpackInt]

/-- 2の補数の符号つきの整数: `0xff` の `c` は -1。 -/
theorem unpackInt_neg_one : unpackInt [255] false true = -1 := by decide

/-- `"hello".unpack("C*")` はバイトの値の配列。 -/
theorem unpackRun_hello_C_star :
    unpackRun [104, 101, 108, 108, 111] [67, 42] = ([.int 104, .int 101, .int 108, .int 108, .int 111], none) := by
  decide

/-- `"hello".unpack("l")` はリトルエンディアンの4バイトの整数。 -/
theorem unpackRun_hello_l :
    unpackRun [104, 101, 108, 108, 111] [108] = ([.int 1819043176], none) := by
  decide

/-- `"hello".unpack("C9")` は、足りない数だけ末尾に nil を置く。 -/
theorem unpackRun_hello_C9 :
    unpackRun [104, 101, 108, 108, 111] [67, 57] =
      ([.int 104, .int 101, .int 108, .int 108, .int 111, .pad, .pad, .pad, .pad], none) := by
  decide

/-- `"hello".unpack("a2A*")`。 -/
theorem unpackRun_hello_a2_A_star :
    unpackRun [104, 101, 108, 108, 111] [97, 50, 65, 42] = ([.bin [104, 101], .bin [108, 108, 111]], none) := by
  decide

/-- `"abc".unpack("Cx9")` は最初の値を取り出してから `x outside of string`（`unpack1` はこの値を返す）。 -/
theorem unpackRun_abc_C_x9 :
    unpackRun [97, 98, 99] [67, 120, 57] = ([.int 97], some (.arg "x outside of string")) := by
  decide

/-- `"aGVsbG8=".unpack("m")` は base64 を読んだ `"hello"`。 -/
theorem unpackRun_base64 :
    unpackRun [97, 71, 86, 115, 98, 71, 56, 61] [109] = ([.bin [104, 101, 108, 108, 111]], none) := by
  decide

end SpinelSem
