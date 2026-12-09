# each_cons の窓で、内の each の break が値を持ち、抜ける条件が一般の式の形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-break-val.md で、Hash の `each_slice(k)` の区切りを `s.each { |kv| break w if cond; t += kv[sel] }`
で回す形を一般の補題 `pairs_each_add_until` で示した。次の候補として、同じ形を `each_cons` の窓で試すことを挙げていた。

## 決めたこと

意味論は変えず、次の候補2つ（`each_cons` の窓で同じ形、足す部分も一般の式に）を一緒に扱った。

### 一般の補題（`lean/SpinelSem/HashSliceConsDirectLemmas.lean`）

- `pairs_each_add_untilG`: `ps.each { |kv| break w if cond; t += ge }` の形。足す式 `ge : RubyM Value` は、`u0` 番目より前の
  `t` 番目の組で「状態を変えずに整数 `f (a + t)` を返す」ことだけを前提にする。組が配列であること（`hp`）も要らなくなった
- `pairs_each_add_until` は主張を変えずに `pairs_each_add_untilG` の系として証明し直した（`ge` を `kv[sel]` にする）

### 仕様の例

- `tests/programs/hash_cons_break_val.rb` の `hash_cons_break_neg(h, k)`（`pairs_each_add_until` がそのまま使えた）:
  `h.each_cons(k) { |w| x = w.each { |kv| break kv[1] if kv[1] < 0; t += kv[0] }; t += x if x.is_a?(Integer) }`
- `Specs/HashConsBreakVal.lean` の `hash_cons_break_neg_call`: 窓（`j` 番目から `k` 個の組）ごとに、前から値が 0 以上で続く組の
  キーと、そのあとに値が負の組があればその値を足したもの（`consBreakNegSum`）の和を返す
- `each_slice` の版とは、条件（組の値と定数 0 の比較）、`break` の値（組の値）、足す要素（キー、`sel = 0`）を変えた。補題の
  前提「`u0` 番目より前の組では状態を変えずに値を返し、`u0` 番目の組では `break w` する」を満たせば形を問わないことの例になる
- 同じファイルの `hash_cons_break_prod(h, k)`: `x = w.each { |kv| break kv[0] if kv[0] == kv[1]; t += kv[0] * kv[1] }`。
  `hash_cons_break_prod_call` は、窓ごとに、前からキーと値が異なる組が続くあいだのキーと値の積と、そのあとにキーと値が等しい
  組があればそのキーを足したもの（`consBreakEqSum`）の和を返す。足す式は `pairs_each_add_untilG` の `ge`。積が整数のモードに
  収まることを前提にする
- 外は `hash_each_cons_stopsET`（`W := False`）。窓の位置は `j` で、`each_slice` の `j * K`・`min K (L - j * K)` が `j`・`K` になるだけ

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内のブロックの本体を「足す」以外の状態の書き換え（ほかの変数・配列への `<<`）にした形
- `pairs_each_add_untilG` を組でない要素の配列（`each_slice` の Range・配列の区切り）にも当てはめた例
