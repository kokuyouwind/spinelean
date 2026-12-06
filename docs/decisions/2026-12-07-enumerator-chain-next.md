# 段階126: Enumerator を受け手にした each_slice・each_cons・reverse_each の Enumerator の next（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階125 の次の候補のうち
「Enumerator を受け手にした `each_slice` などの `next`」を選んだ。凍結した主張は変えていない。

## CRuby 4.0.4 の挙動

`3.times.each_slice(2)` の Enumerator の `next` は、Fiber の中で `3.times` の Enumerator の `each` を回し、組み立てかけの塊を
Fiber の中に持ったまま止まる。次の `next` は止めたところから続ける。

```ruby
e = 5.times.each_slice(2)
p e.next, e.next, e.next  # [0, 1] / [2, 3] / [4]
e.next rescue p :stop     # :stop
```

## 意味論（`Eval.lean`）

意味論の `next` は、呼ぶたびに `%each_pack` を最初から回し直して `i` 番目の値で止める（段階53）。元をたどった受け手が回すたびに
同じ値の列を出すなら、回し直しても Fiber で続きから回したのと同じ値になる。段階124 では受け手の元をたどらずに、Enumerator を受け手にした
`each_slice`・`each_cons`・`reverse_each` の `next`・`peek` をまとめて意味論の対象外にしていた。

- 新しい内部のメソッド `Enumerator#%restartable`（`enumrRestartableE`）: 受け手が Enumerator ならその `%restartable` を聞き、
  Integer・Range なら true、ArithmeticSequence の内部の配列（`aseqName`）なら true、それ以外（Array・Hash・String・利用者のオブジェクト）は false
- `enumrNextOkE`: Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` は、受け手の `%restartable` が true なら扱い、
  false なら今までどおり意味論の対象外
- 受け手が配列などの形（`[1, 2, 3].each.each_slice(2).next`）は、あいだに配列を書き換えると食い違いうるので対象外のまま

`EnumrFree` の名前の一覧（`enumrNextNames`）は変えず、仕様の証明では `NoDef ms "Enumerator#%restartable"` を別に取る
（一覧を変えると、それを使う既存の補題の主張が変わるため）。

## 証明（`EnumrSliceNextLemmas.lean`）

- `enumr_each_slice_stopsW`: 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わる（`PackStopsW`）なら、
  その `each_slice(n)` は `ys` を `n` 個ずつに分けた塊（`sliceAt ys n i`）の新しい配列を順に渡して終わる。
  ブロックの中の組み立てかけの塊は `slicePart` で表す（不変条件 `SliceInv`）
- `enumr_slice_enumr_packStopsW`: その `each_slice` の Enumerator の `%each_pack` も同じ（`packStopsW_layer`）
- `slice_nextOkNil`: 受け手の `%next_ok` が nil で `%restartable` が true なら、`each_slice` の Enumerator の `%next_ok` も nil
- `times_slice_next`・`times_slice_next_end`: `n.times.each_slice(m)` の `next` は `i` 番目の塊の新しい配列を返し、
  最後まで回ったら StopIteration を起こす

## 仕様（`tests/programs/enumerator_chain_next_spec.rb`・`Specs/EnumeratorChainNextSpec.lean`）

- `slice_count_call`: `n.times.each_slice(w)` を `loop` と `next` で最後まで回した回数は `sliceLen n.toNat w`
- `first_slice_call`: `n > 0` なら `n.times.each_slice(w).next` は `[0, …, min(n, w) - 1]`

## 差分テスト

- `tests/programs/enumerator_chain_next.rb`: Integer の `times`・`upto`・`downto`、Range の `each`・`reverse_each`、`step`
  （Integer・Float）を元にした `each_slice`・`each_cons`・`reverse_each` の `next`・`peek`・StopIteration・`rewind`、
  2段の `each_slice`。CRuby・Spinel・意味論で一致する
- `tests/programs/enumerator_chain_next_more.rb`（`spinel-refuses`）: ブロックなしの `map`・`with_index` に続く `each_slice` の `next`。
  CRuby と意味論で一致する（Spinel はコンパイルを断る）

## 対象にしなかったもの

- 元をたどった受け手が Array・Hash・String の形の `next`（上）
- `each_cons`・`reverse_each` の `next` の一般の補題（意味論では扱い、差分テストで確かめた。証明は `each_slice` だけ）
- 回数が `2^970` を越える Float の `step`、main に残る警告の掃除（段階125 から残るもの）
