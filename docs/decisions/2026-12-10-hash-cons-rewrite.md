# ブロックが受け手の Hash の既にあるキーを書き換える Hash の each_cons（2026-12-10）

## 背景

docs/decisions/2026-12-10-array-cons-grow.md で、配列の `each_cons` の補題を、読む要素の列を利用者のブロックの不変条件で言う形
（`arr_each_cons_grow`）にした。その次の候補が、Range・Hash の `each_cons` の補題も同じ形にすることと、Hash の既にあるキーの書き換え
（docs/decisions/2026-12-10-array-slice-grow.md の残り）だった。

CRuby の Hash の `each_cons` は `Enumerable#each_cons` で、組を `Hash#each`（`rb_hash_foreach`）で集める。`each` は組にたどり着いた
ときにその組を読むので、回している最中にブロックがまだ読んでいない組の値を書き換えると、書き換えた値が後の窓に入る。回している最中の
`h[k] = v` は、新しいキーなら RuntimeError、既にあるキーなら値だけを書き換える。

意味論の Hash の `each_cons` は Enumerable の本体（`hashEachConsBody`）で、窓を組み立てるブロックを `%each_assoc` に渡す。
`%each_assoc`（`hashIterO`・`hashAssocBlk`）は回す数を始めに決め、組は `i` 回目にそのときのヒープから読む（`hashEntry?`）。
`Hash#[]=` は回している最中でも既にあるキーなら書き換える（`hashSendCore`）。なので意味論は CRuby と同じ動きをし、変えていない。

Range の要素は書き換えられないので、Range の `each_cons` の補題は今の形（`range_each_cons_stopsGEF`）のままにした。

## 決めたこと

- 一般の補題 `hash_each_cons_mut` を足した。読む組の列 `F` を前もって与え、利用者のブロックの不変条件 `J` が Hash の中身を言う形。
  前提は、`j = i + 1 - n` 個の窓を渡したあとの Hash の `i` 番目の組が `F[i]`（`hread`）で、組の数は呼んだときと同じ（`F.length`）。
  利用者のブロックは受け手の Hash を書き換えてよい。結論は、回し終えたとき・`break` や例外で抜けたときの状態が、`J`・`Q` が成り立つ
  状態の「動いている `each` の数」を1つ戻したもの（`hashIterSet (· - 1) a`）であること。証明は `each_assoc_stops` を、組の値が
  書き換わる形の `each_assoc_mut` に置き換えた
- これまでの `hash_each_cons_stopsETXI` は、`J` に「Hash は呼んだときの組で回している最中」とヒープの書き換えの範囲を足した不変条件で、
  `hash_each_cons_mut` から主張を変えずに証明し直した
- 仕様の例 `tests/programs/hash_cons_rewrite.rb` の `cycle_vals(h, k)`（`h.each_cons(k) { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x) }; h`）。
  キーが `0, 1, …, L - 1` の Hash で、`j` 番目の窓は `j + k` 番目の組の値を `j` 番目の組の値に書き換え、`j + k` 番目の組はその後に
  読むので、`0 < k ≤ L` なら値ははじめの `k` 個を繰り返したもの（`j` 番目は `vs[j % k]`）になる

## Spinel との差

Spinel は Hash の `each_cons`・`each_slice` で、回す前の値で組を作る（書き換えた値が後の窓・区切りに入らない）。`Hash#each` は正しい。
下書きは非公開の Artifact「Spinel バグ報告の下書き」の reports/2026-12-10-hash-slice-cons-stale-values.md（束 T10）。テストプログラムに
`# spinel-bug:` の注釈をつけた。

## 次の候補

- Hash の `each_slice` も読む組の列を `J` で言う形に（満ちていない最後の区切りで受け手の Hash に書く形と合わせて）
- 外のブロックが受け手の Hash に新しいキーを足そうとして RuntimeError になる形の仕様
