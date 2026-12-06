# 下書き: Array#each の Enumerator の next が、作ったときの配列の要素を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階51（2026-12-03）で Enumerator の `next` を意味論に入れるとき、`next` のあいだに配列を書き換える形を CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_enumerator_next_live_array.rb`。
> 束: T19・優先度: A

---

## `Enumerator#next` on `Array#each` does not see changes to the array

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
a = [1, 2, 3]
e = a.each
p e.next   # 1
a[1] = 20
a.push(4)
p e.next   # CRuby: 20   Spinel: 2
p e.next   # CRuby: 3    Spinel: 3
p e.next   # CRuby: 4    Spinel: StopIteration
```

In CRuby, `next` resumes `Array#each` in a Fiber, and `each` reads `a[i]` and the current length at each step, so the external
iterator sees elements written or pushed after it was created. Spinel seems to iterate over the elements (and the length) as they
were when the Enumerator was made, so the result differs silently.

Expected: the same values as CRuby (`1`, `20`, `3`, `4`).

The same happens with `Array#reverse_each` (added in stage 117, `tests/programs/spinel_bug_reverse_each_next_live_array.rb`).
In CRuby the Fiber keeps its index and reads the length again when it resumes (`rb_ary_reverse_each` continues from the new end
when the array got shorter):

```ruby
b = [1, 2, 3, 4, 5]
f = b.reverse_each
p f.next   # 5
b.pop
b.pop
b.pop
p f.next   # CRuby: 2    Spinel: 4
p f.next   # CRuby: 1    Spinel: 3
```
