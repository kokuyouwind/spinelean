# Hash の each・each_slice・each_with_object（ブロックなし）の Enumerator の select・count のブロックで、回している最中の受け手の
# Hash を h[k] で読む。回しているあいだも Hash の組は変わらないので、読んだ値は組の値と同じ（docs/decisions/2026-12-10-hash-enumr-lookup-select.md）。

# そのキーで引いた値が正の組を集める
def each_select_lookup(h)
  h.each.select { |kv| h[kv[0]] > 0 }
end

# 最初の組のキーで引いた値が正の区切りの数
def slice_count_lookup(h, n)
  h.each_slice(n).count { |s| h[s[0][0]] > 0 }
end

# そのキーで引いた値が memo より大きい組の数
def ewo_count_lookup(h, o)
  h.each_with_object(o).count { |kv, m| h[kv[0]] > m }
end

h = { 1 => 5, 2 => -1, 3 => 7 }
p each_select_lookup(h)
p each_select_lookup({})
puts slice_count_lookup(h, 2)
puts slice_count_lookup({ 4 => -8, 5 => 9, 6 => 1, 7 => 0 }, 1)
puts ewo_count_lookup(h, 4)
puts ewo_count_lookup({}, 1)
