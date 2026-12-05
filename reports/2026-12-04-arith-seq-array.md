# 下書き: ブロックなしの step が返す ArithmeticSequence が配列になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階81（2026-12-04）で、ブロックなしの `step` が返す Enumerator::ArithmeticSequence を意味論に入れ、
> CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_arith_seq_array.rb`。
> 一覧: `reports/README.md` の束 T25。

---

## `Integer#step` / `Range#step` without a block return an Array instead of an `Enumerator::ArithmeticSequence`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
s = 1.step(10, 3)
p(s == [1, 4, 7, 10])
# CRuby:  false
# Spinel: true

p((-1).step(-11.87, -4).first)
# CRuby:  -1
# Spinel: -1.0

p((1..10).step(3).each_with_index { |v, i| v + i })
# CRuby:  1..10
# Spinel: [1, 4, 7, 10]

p 1.step(10, 3).begin
# CRuby:  1
# Spinel: undefined method 'begin' for an instance of Array (NoMethodError)

e = 1.step(4, 2)
p e.next
# CRuby:  1
# Spinel: undefined method 'next' for an instance of Array (NoMethodError)
```

The values that `each`, `to_a`, `map`, `sum`, `size`, `first(n)` and `last(n)` give agree with CRuby, so most programs are
not affected. The differences come from the object being an Array:

- `==` with an Array is true (CRuby compares only with another ArithmeticSequence)
- `first` without an argument returns the first element of the Array; CRuby returns `begin` as it is (an Integer when the
  receiver is an Integer, even if the elements are Floats)
- `each_with_index` / `with_index` with a block return the Array; CRuby returns the receiver of `step` (the Integer or the Range)
- `begin`, `end`, `step`, `exclude_end?`, `next`, `peek` and `rewind` raise NoMethodError; `inspect` shows the Array
  (`[1, 4, 7, 10]` instead of `(1.step(10, 3))`)

Because the sequence is built as an Array, `with_index(offset)` (a method of Enumerator, not Array) is missing, and an endless
sequence never finishes being built (found in stage 103, 2026-12-05):

```ruby
p 1.step(10, 3).with_index(1).to_a
# CRuby:  [[1, 1], [4, 2], [7, 3], [10, 4]]
# Spinel: undefined method 'with_index' for an instance of Array (NoMethodError)
```

`1.step(nil, 2).with_index(10) { |v, i| break [v, i] if v > 7 }` is `[9, 14]` in CRuby; the program compiled by Spinel stops
with "unhandled exception: out of memory" (it seems to build the endless sequence as an Array first). The test harness now
runs Spinel's programs under a 4 GiB address-space limit (`SPINEL_RUN_MEM`) so that this does not exhaust the machine.

CRuby also has two corner cases where its own result looks odd, and Spinel's result is arguably better; they may be better
left out of a report: `(1...1).step(1).first` is `1` in CRuby (Spinel: `nil`), and `(-16...-16).step(5).last` is `-21` in CRuby
(Spinel: `nil`).
