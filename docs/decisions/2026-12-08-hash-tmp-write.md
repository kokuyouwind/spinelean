# Hash を約束の形に入れる: 回しているあいだだけ書き換えて戻す番地（2026-12-08）

## 背景

Hash から直接作った Enumerator（`h.each`・`h.each_slice(k)` など）は、これまでの約束の形（`ChunkStopsW`・`ChunkStopsE`）に乗らなかった
（docs/decisions/2026-12-08-aseq-slice-cons-wi-rev.md）。

- Hash の繰り返し（`%each_assoc`）は、回し始める前に Hash 自身の「動いている `each` の数」を1つ増やし、終わったら（`break`・例外で
  抜けても）1つ減らす（`hashIterSet`。CRuby の `hash_foreach_ensure`）。Hash の番地は呼び出しより前にあるので、「ブロックを呼ぶときの
  ヒープは、呼び出しの前のヒープから `W` の番地だけを書き換えたもの」に乗らない。`W` に Hash の番地を入れると、呼び出しが終わったあとも
  書き換わったかもしれないことになり、包む側の `reverse_each` が値を集める不変条件（「ヒープは呼んだときのヒープの末尾に足しただけ」）が
  崩れる
- 渡す組 `[k, v]` は毎回ヒープの末尾に新しく作る配列で、値の列が前もって決まらない

## 決めたこと

意味論は変えず、約束の形を広げた。

### 回しているあいだだけ書き換えて戻す番地 `T`（`lean/SpinelSem/TmpWriteProtocol.lean`）

`ChunkStopsWT W T`・`ChunkStopsET W T` は、`ChunkStopsW W`・`ChunkStopsE W` に番地の集まり `T` を足した形。

- ブロックに値を渡すときのヒープは、呼び出しの前のヒープ `h` から `W` と `T` の番地を書き換えたもの
- 正常に終わったときのヒープは、`h` から `W` の番地だけを書き換えたもの（`T` は戻っている）
- 呼ぶ側の不変条件 `J` は `T` の番地の書き換えとヒープの末尾への追加（`HeapUpd T`）で崩れないこと。抜けたときの性質 `Q` は、長さを
  変えない `T` の番地の書き換えで崩れないこと

`T` が空なら元の形と同じ（`chunkStopsET_of_E`・`chunkStopsE_of_ET`・`chunkStopsWT_of_W`）。`Q` の条件を「長さを変えない書き換え」に
限ったのは、`T` が空のときに何も要らなくするため（元の `ChunkStopsE` は `Q` について何も仮定しない）。

ほかの案として、`W` に Hash の番地を入れたまま包む側の不変条件をゆるめる形を考えたが、利用者のブロックに値を渡すとき Hash が元に戻って
いることを言えなくなるのでやめた。`reverse_each` は値を集め終えてから利用者のブロックを呼ぶので、`T` つきの形なら利用者のブロックから
見た約束はこれまでと同じ `ChunkStopsE W` になる。

### 包む側の補題の `T` つきの形（旧形は系）

- `enumr_reverse_each_stopsGHT`（`EnumrRevNextLemmas.lean`）: 中の `%each_pack` を `ChunkStopsWT Win T` で受ける。値を集めるあいだの
  不変条件を「ヒープは呼んだときのヒープの末尾に足しただけ」から「呼んだときのヒープから `T` の番地だけを書き換え、末尾に足した」に
  ゆるめ、集め終えたとき（`T` は戻っている）に元の形に戻す（`heapUpd_restore`）。`enumr_reverse_each_stopsGH` はその系
- `wi_chunkStopsET`（`WiSelfLemmas.lean`）: `with_index` の段。`wi_chunkStopsE` はその系
- `wi_reverse_each_stopsELRT`（`WiRevEachLemmas.lean`）: `with_index(o).reverse_each`。`wi_reverse_each_stopsELR` はその系

### Hash の `each` の Enumerator（`lean/SpinelSem/HashEnumRevLemmas.lean`）

- `assocR es L0`: `i` 回目の値は番地 `L0` 以上の配列で、中身は `i` 番目の組 `[k, v]`（値をヒープの関係で言う）
- `hash_each_enumr`: ブロックなしの `h.each` は Hash と `%each_assoc` を覚えた Enumerator を作る
- `hash_enum_chunkStopsET`: その `%each_pack` は `ChunkStopsET W (· = a)`（`a` は Hash の番地）で組の配列を順に渡す
- `hash_each_reverse_each_stopsE`・`hash_wi_reverse_each_stopsE`: `h.each.reverse_each { ... }`・`h.each.with_index(o).reverse_each { ... }`

仕様の例:

- `tests/programs/hash_each_rev.rb`・`Specs/HashEachRev.lean` の `hash_last_over_call`: `h.each.reverse_each { |k, v| ... break ... }`
  は値が `m` を超える最後の組のキーを返す
- `tests/programs/hash_wi_rev.rb`・`Specs/HashWiRev.lean` の `hash_wi_last_over_call`: `h.each.with_index(1).reverse_each { |kv, i| ... }`
  は値が `m` を超える最後の組の位置（1 から）を返す

## Spinel との差

`h.each.reverse_each` は固定版の Spinel でも一致する。`with_index` に続く `reverse_each` はこれまでと同じくコンパイル時に断る
（`hash_wi_rev.rb` に `# spinel-refuses:` の印）。

## 次の候補

- Hash から直接作った `each_slice`・`each_cons` の `with_index(1).reverse_each`。Hash の `each_slice` は Enumerable の本体で、
  区切りを組み立てるブロックに組の配列を渡す。区切りの補題（`slice_blk_*`・`cons_blk_*`）は渡す値の列 `ys` が前もって決まっている形
  なので、値をヒープの関係で受ける形（`assocR` のように、区切りの中身を「番地の列とその中身」で言う）が要る
- `ChunkStopsET` を `each_slice`・`each_cons` の段（`enumr_each_slice_stopsGEF` など）にも広げる
