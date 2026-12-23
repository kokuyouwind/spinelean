# 配列の `map`・`flat_map` の Enumerator を `next` で回しているあいだに配列を短くしても、StopIteration の `result` には、
# 渡した値の数だけ nil が入る（docs/decisions/2026-12-23-enumerator-next-result.md。Spinel のテスト
# test/stop_iteration_result_root.rb で見つかった食い違い）
def drain(e)
  while true
    p e.next
  end
rescue StopIteration => x
  p x.result
end

items = [1, 2, 3]
e = items.map
p e.next
items.clear
drain(e)
drain(e)
items.push(7)
drain(e)
e.rewind
drain(e)

items = [1, 2, 3]
e = items.flat_map
p e.next
p e.next
items.pop(2)
drain(e)

items = [1, 2, 3]
e = items.map
p e.next
items.shift
items[0] = 9
drain(e)

items = [1, 2, 3]
e = items.map
p e.next
p e.peek
items.clear
drain(e)

items = [1, 2, 3]
e = items.map.with_index
p e.next
items.push(4)
drain(e)

items = [3, 1, 2]
e = items.reject
p e.next
drain(e)
drain(items.each)
