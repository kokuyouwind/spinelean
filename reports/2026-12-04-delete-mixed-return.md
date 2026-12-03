# 下書き: Integer と Float が混ざった配列の delete が、要素ではなく引数を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階79（2026-12-04）で、意味論の Array#delete を Float の要素に広げ、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_delete_mixed_return.rb`。
> 一覧: `reports/README.md` の束 T23。

---

## `Array#delete` returns the argument instead of the deleted element for a mixed Integer/Float array passed to a method

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def remove(xs, v)
  xs.delete(v)
end
p remove([1, 1.0, 2], 1)
# CRuby:  1.0
# Spinel: 1
p remove([2.0], 2)
# CRuby:  2.0
# Spinel: 2.0
p [1, 1.0, 2].delete(1)
# CRuby:  1.0
# Spinel: 1.0
```

CRuby's `rb_ary_delete` returns the last element that was `==` to the argument (here `1.0`), not the argument itself.
Spinel gets this right at the top level, and also when `remove` is called only once. It returns the argument
when the same method is also called with a Float array, so that the parameter types are widened. The array itself is updated correctly in both cases.
