# 段階101: 受け手に新しいキーを足すブロックの Hash#group_by（lean/SpinelSem/Specs/GroupRaise.lean）
# spinel-bug: reports/2026-12-02-hash-each-add-key-kept.md
# group_by は Hash の each（%each_assoc）でブロックを呼ぶ。each の間に新しいキーを足すと RuntimeError になり、
# group_by も同じ例外で止まる。each の数は戻るので、そのあとは Hash にキーを足せる。

# 1回目のブロックで新しいキーを足す: group_by は RuntimeError で止まり、Hash は元のまま
def hash_group_raise(h)
  h.group_by { |k, v| h[k + 100] = v; v }
end

# 例外を拾ってから足す: each の数が戻っているので足せる
def hash_group_rescue(h)
  begin
    h.group_by { |k, v| h[k + 100] = v; v }
  rescue RuntimeError => e
    h[0] = -1
    [e.message, h]
  end
end

begin
  hash_group_raise({ 1 => 10, 2 => 20 })
rescue RuntimeError => e
  puts e.message
end
p hash_group_rescue({ 1 => 10, 2 => 20 })
p hash_group_rescue({ 5 => "a" })
