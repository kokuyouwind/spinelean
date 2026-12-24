# `minmax`・`max(n)` のブロックと、`sort_by.with_index` を読む（2026-12-24）

## 決めたこと

意味論にないブロックつきのメソッドのうち、意味論にある呼び出しを組み合わせれば同じ結果になるものを、
Ruby から意味論の AST への変換（`harness/ast_block_twin.rb`）で読み替える。`Eval.lean` は変えない。

| 形 | 読み方 | 受け手 |
| --- | --- | --- |
| `v.minmax { … }` | `s = v.sort { … }; [s.first, s.last]` | Array・始まりが Integer の Range |
| `v.max(n) { … }`・`v.min(n) { … }` | `v.sort { … }.reverse.first(n)`（`min` は `reverse` なし） | Array・始まりが Integer の Range |
| `v.index(x) { … }`・`find_index`・`rindex` | `v.index(x)`（CRuby もブロックを使わない） | Array |
| `v.sort_by.with_index(n) { \|x, i\| … }` | 番号を数える変数を足した `v.sort_by { \|x\| … }` | Array・Range |

最後の形は `sort_by`・`group_by`・`take_while`・`drop_while`・`find`・`find_index`・`partition`・`min_by`・`max_by` と `each_with_index` で読む。
受け手がほかのクラスなら、元の呼び出しのまま残る。

`sort` に読み替えてよいのは、意味論の `Array#sort` が、結果の決まらないブロックを対象外にするため。
違う値が等しくなる比べ方・副作用のあるブロック・途中で抜けるブロックは、`minmax` でも対象外で止まる。

## 結果

いまの main に、ほかの変更と一緒に取り込んで比べた。関係するテスト 451 本の一致は 143 本から 154 本に増え、一致しなくなったものはない。

始まりが Integer でない Range の `minmax { … }` は、まだ対象外で止める。先に進めると、前からある意味論の誤りに当たるため
（`range_boxed_minmax.rb`）。`(...2.5).minmax` は、CRuby では「cannot exclude non Integer end value」の TypeError、
意味論では RangeError になる。`Eval.lean` を変える別の変更で直す。

## 確かめ方

- `harness/block_value_check.rb`（`make check` の `block-value-check`）に、上の形を足した
- `tests/programs/block_twins.rb`

前からあった誤りも1つ直した。凍った Hash の `h.delete(k, &f)` は、キーがないとき、FrozenError にならずに `f` の値を返していた。

## 残り

- ブロックを書いた `h.delete(k) { … }`。読み替えると、Array の `delete` の証明がある `tests/programs/array_shift_uniq.rb` の AST が変わるので、評価器に足す
- `a.find`・`a.sort_by`・`a.take_while` などが返す Enumerator を、値として持ち回る形。評価器の変更が要る。
