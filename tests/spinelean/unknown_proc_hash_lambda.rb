# Hash の each から作った Enumerator に、引数2つの lambda を渡す形は対象外で止まる
# （docs/decisions/2026-12-24-instance-exec-fixes.md）
f = [->(k, v) { [k, v] }, nil][0]
p({ a: 1 }.each.map(&f))
