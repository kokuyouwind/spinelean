# Hash の each・each_slice・each_with_object（ブロックなし）の Enumerator の map のブロックで、回している最中の受け手の Hash を
# h[k] で読む。回しているあいだも Hash の組は変わらないので、読んだ値は組の値と同じ（docs/decisions/2026-12-10-hash-has-enumr.md）。

# 組ごとに、そのキーで引いた値を集める
def each_map_lookup(h)
  h.each.map { |kv| h[kv[0]] }
end

# 区切りごとに、最初の組のキーで引いた値を集める
def slice_map_lookup(h, n)
  h.each_slice(n).map { |s| h[s[0][0]] }
end

# 組ごとに、そのキーで引いた値が memo より大きいかを集める
def ewo_map_lookup(h, o)
  h.each_with_object(o).map { |kv, m| h[kv[0]] > m }
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p each_map_lookup(h)
p each_map_lookup({})
p slice_map_lookup(h, 2)
p slice_map_lookup({ 4 => 8, 5 => 9, 6 => 1, 7 => 0 }, 3)
p ewo_map_lookup(h, 4)
p ewo_map_lookup({}, 1)
