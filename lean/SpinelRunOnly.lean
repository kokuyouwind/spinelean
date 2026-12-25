import SpinelDecode

/-!
# spinel-sem-run: `spinel-sem <cruby|spinel> [fuel]` だけをする速い実行ファイル

差分テストは意味論の実行を1回の `make check` で何千回も起動する。`spinel-sem` は証明や Lean 本体のモジュールを import していて、起動のたびに
その初期化が走るので、実行だけを分けた。中身は同じ（SpinelDecode.lean の `runMain`）。証明の外で、テストのための道具。
-/

def main : List String → IO UInt32
  | ["serve"] => SpinelRun.serve
  | args => SpinelRun.runMain args
