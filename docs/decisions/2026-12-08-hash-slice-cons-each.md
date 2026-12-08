# Hash の each_slice・each_cons の区切り・窓を、ブロックの中で each で回して組を全部読む仕様（2026-12-08）

## 背景

docs/decisions/2026-12-08-hash-slice-cons-contents.md で、Hash から直接作った `each_slice(k)`・`each_cons(k)` の Enumerator の
`with_index(1).reverse_each` のブロックが、区切り・窓の決まった位置の組（`s[0][1]` など）を読む仕様を示した。区切り・窓の組を
全部読むには、ブロックの中で `s.each { |kv| ... }` と回す。外のブロック（`reverse_each`）の1回ぶんの中に、内のブロック（`each`）の
繰り返しが入る形で、入れ子のブロックの不変条件が要る。

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

### 入れ子の `each` の補題（`lean/SpinelSem/HashSliceConsEachLemmas.lean`）

- `pairs_each_add`: 組の配列 `ps`（空でない）の `t` 番目の `sel` 番目が整数 `f (a + t)` のとき、`ps.each { |kv| t += kv[sel] }` は
  配列を返し、環境の `t` を `base` から `base + rangeSum f a ps.length` に進める。ヒープ・出力・frames は変えない。
  内の不変条件は「`u` 回目のあと環境は、`u = 0` なら元の環境、それ以外は `t` だけ書き換えた環境」（`Env.set` は鍵を先頭へ
  移すので、`u = 0` だけ形が違う）。空でないことを前提にして、結論は `E.set "t" …` の1つの形にした。外のブロックの1回ぶんの
  証明では、`erw [pairs_each_add …]` で内の繰り返しを1歩で済ませられる
- `restore_kv_set`: ブロックの変数 `kv` を外したあとの環境（`kv` を持たない環境で、`t` を書き換えた形にそろう）
- `rangeSum f a u`: 前から `u` 個の和（内の `each` は前から足す。外の `reverse_each` は後ろから足すので、外は今までどおり `tailSum`）
- `assocSliceR_get`・`assocConsR_get`: 区切り・窓の配列の中身 `ps` の長さと、`ps[t]` が Hash の組の配列であること
  （`assocSliceR_at` は1つの位置を `arrIndex` で読む形。`each` が渡す要素は `ps[t]` なのでこちらを使う）

### 仕様の例（`tests/programs/hash_slice_cons_each.rb`・`Specs/HashSliceConsEach.lean`）

- `hash_slice_all_vals_call`: `h.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; s.each { |kv| t += kv[1] } }`
  （`rescue IndexError` で囲む）は、位置が `m` 以上の区切りの組の値を全部足したもの（区切りごとの和 `sliceValSum` の `tailSum`）を返す
- `hash_cons_all_keys_call`: `h.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; w.each { |kv| t += kv[0] } }` は、
  位置が `m` 以上の窓の組のキーを全部足したもの（窓ごとの和 `rangeSum kf j k` の `tailSum`）を返す。窓は重なるので同じ組を何度も足す

和が整数のモードに収まることは前提（後ろの `i` 個の区切り・窓の和に、`i + 1` 個目の前から `u` 個を足した途中の値ごと）。

## Spinel との差

`with_index` に続く `reverse_each` は固定版の Spinel がコンパイル時に断る（`# spinel-refuses:` の印）。CRuby と意味論は一致する。

## 次の候補

- 内のブロックが `break` で抜ける形（`s.each { |kv| break if …; … }`。内の `break` は内の `each` だけを抜ける）。`pairs_each_add` を
  `each_arr_stops` の形に広げる
- Hash を受け手にした `each_slice`・`each_cons` を `with_index` なしで直接ブロックつきで呼ぶ形（`hash_each_slice_stopsET` を
  `ChunkStopsE` の形に落とした仕様の例）
