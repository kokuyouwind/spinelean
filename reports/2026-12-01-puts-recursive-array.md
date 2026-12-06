# 下書き: 自分を含む配列を `puts` すると、1段深く出してから `[...]` を出す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階21（2026-12-01）で配列の `puts` を意味論に入れるとき、自分を含む配列で CRuby と比べた。
> テスト: `tests/programs/spinel_bug_puts_recursive_array.rb`（`# spinel-bug:`）。意味論は CRuby と同じく `[...]` の1行を出す（両モード）。
> 束: T12・優先度: C

---

## `puts` of an array that contains itself prints one extra level before `[...]`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
b = [1]
b.push(b)
puts b
# CRuby:  1
#         [...]
# Spinel: 1
#         1
#         [...]

c = [1, [2]]
c[1].push(c)
puts c
# CRuby:  1, 2, [...]
# Spinel: 1, 2, 1, [...]
```

`b.to_s` / `b.inspect` (`[1, [...]]`) and `puts [b]` agree with CRuby; only the outermost `puts b` differs.

CRuby's `io_puts_ary` runs under `rb_exec_recursive`, so the array being printed is marked before its elements
are visited, and the first time it is met again it prints `[...]`. In Spinel, `sp_poly_puts` (POLY_ARRAY) and
`sp_puts_elems` push the array onto the `SP_POLY_RECUR_PUTS` table, but the outermost `puts b` seems to walk the
elements without pushing `b` itself, so the nested `b` is printed once more (and pushed) before the recursion is
detected. (This is a guess from reading `lib/spinel_rt.h` / `lib/sp_poly_cold.c`; not confirmed in the generated C.)

Expected: the same lines as CRuby (`1` and `[...]` for the first example).
