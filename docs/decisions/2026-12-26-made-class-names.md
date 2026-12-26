# 書き換えが足すクラスの名前と、意味論の PR で流す検査（2026-12-26）

## 困りごと

main（40e1f167）の `make check` で、`sym-block-check` と `boundary-int-check` が落ちた。どちらも #571 の後から。

- `p({ a: 1 }.map.min_by(&:first))` で、CRuby は `[:a, 1]` を出し、意味論は NoMethodError になった。#571 から、意味論は、ない名前の呼び出しを
  NoMethodError と決める（2026-12-25-missing-methods.md）。書き換えが足すクラスは、名前に `__sr_` があるかで見分けて対象外にする。
  保存した Enumerator の代わりのクラスは `Stored__sr` という名前で、`__sr_` がないので漏れていた。`&:sym` で渡すメソッドは、このクラスに定義を置けない
- `boundary-int-check` は、意味論が前より多くの式で決まるようになったのに、印を直していなかった

#571 は意味論を変える PR なのに、PR の検査ではどちらも流れなかった。2つとも `check-multi` の検査で、`make check-pr` は意味論を変えたときに
`check-diff` だけを足していた。

## 決めたこと

- `Stored__sr` を `Stored__sr_v` にする。意味論は変えない。`Lazy__sr` など、ほかの `__sr` で終わる名前のクラスは、CRuby にあって代わりのクラスに
  ないメソッドを呼ぶと対象外で止まることを、式を20個ほど動かして確かめたので、変えない
- 意味論を動かす Lean のファイルを変えたら、`make check-pr` は `check-multi` も全部流す
- `boundary_int_cases.txt` の印をつけ直す。`(1..).max(-2**63-1) { … }` と `(1..).min(-2**63-1) { … }` は、CRuby が RangeError、Spinel が ArgumentError になる
- `boundary_int_check.rb` は、25個の式を1つのプログラムにして Spinel に渡す。Spinel は同じ名前の変数に入る値を全部見て型を決めるので、
  `x = 15; x.lcm(-4611686018427387905)` は、ほかの式と一緒だと値になり、1つだけだと RangeError になる。違いが出た式は、1つだけで動かし直して比べる
