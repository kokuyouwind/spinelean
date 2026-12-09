# Hash の each_slice(k) と each_cons(k) を直接ブロックつきで呼び、ブロックの中で区切り・窓を each で回す。内のブロックは
# 回している最中の受け手の Hash を h[キー] で読み、値つきの break で抜けるか、引いた値を外の配列に積む
# （docs/decisions/2026-12-10-hash-slice-cons-lookup-push.md）。

# 区切りごとに、前から組のキーで h を引いた値を r に積み、引いた値が負の組に来たらそのキーを break で返す。返った値も積む
# （回し切ると each は区切りの配列を返すので積まない）
def hash_slice_lookup_push(h, k)
  r = []
  h.each_slice(k) do |w|
    x = w.each { |kv| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }
    r << x if x.is_a?(Integer)
  end
  r
end

# 長さ k の窓ごとに、同じことをする
def hash_cons_lookup_push(h, k)
  r = []
  h.each_cons(k) do |w|
    x = w.each { |kv| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }
    r << x if x.is_a?(Integer)
  end
  r
end

p hash_slice_lookup_push({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_slice_lookup_push({ 1 => 2, 3 => 4 }, 3)
p hash_slice_lookup_push({}, 2), hash_slice_lookup_push({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
p hash_cons_lookup_push({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_cons_lookup_push({ 1 => 2, 3 => 4 }, 3)
p hash_cons_lookup_push({}, 2), hash_cons_lookup_push({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
