# spinel-bug: reports/2026-12-07-enumerator-size-snapshot.md
# 段階123: 配列の Enumerator の size は、size を呼んだ時点の配列の長さ（CRuby の ary_enum_length）。
# Spinel は Enumerator を作った時点の長さを返す（T19）
a = [1, 2, 3]
e = a.map
a.push(4)
p e.size
s = a.each_slice(2)
a.push(5)
p s.size
