# Spinel のテストで見つかった CRuby との食い違い8件を直す（2026-12-23）

Spinel のテストのうち、意味論の結果が CRuby と違うと記録されていた8本（PR #470 の計測）を調べた。どれも意味論か `harness/ast.rb` の誤りで、
6本は CRuby と同じ結果になり、2本は意味論・読める範囲の外にした。黙って違う値を返すより、対象外にするほうを選ぶ。

| Spinel のテスト | 原因 | 直し方 |
| --- | --- | --- |
| array_flatten_level_int_range | `flatten(n)`・`flatten!(n)` の深さが C の `int` に収まるかを見ていなかった | 範囲の外は RangeError（`intArgErr?`） |
| hash_transform_values_mutated_key_inside_each | `transform_values!` がキーを探し直して `[]=` していた。ブロックがキーの Array を書き換えると見つからず、キーを足そうとして RuntimeError | いま渡している組の値を置き換える内部のメソッド `%set_assoc` |
| hash_transform_duplicate_entry | 同じ Array を書き換えて2回キーにした Hash の組を、意味論はキーで見分けられない | 2回目を足すところで対象外 |
| included_hook_local_per_includer | `def self.included` を読んで、呼ばずに無視していた | フックの名前の `def self.` を読まない |
| int_modulo_float_fmod | Float・Integer のメソッドに Rational を渡すと TypeError にしていた | `coerce` した値で計算する |
| range_last_n_word_edges | `last(n)` が `終わり - n` を先に作るので、int64 の端で Spinel モードだけあふれた | 集める値だけを計算する |
| rational_fdiv_zero_divisor | `Rational#fdiv(-0.0)` が除数の符号を残していた | CRuby の `nurat_fdiv` と同じく 0.0 で割る |
| string_charset_invalid_range_message | 逆順の範囲のメッセージに、ASCII でない文字も書いていた | 両端が ASCII のときだけ範囲を書く（`trnext`） |

## 同じ原因で直ったもの

テストに出ていない呼び方も、原因が同じものは一緒に直した。

- Rational の引数: Float の `modulo`・`fdiv`・`quo`・`div`・`remainder`・`divmod` は `w.to_f` で、Integer の `modulo`・`divmod` は
  `Rational(n, 1)` で計算する。`Integer#<=>(Rational)` は黙って nil を返していたので、これも比べる。Integer の `remainder`・`ceildiv` と、
  Complex の引数は意味論の対象外にした（前は TypeError）。二項演算子（`x % r` など）は前から正しい
- フック: `included` のほか、`extended`・`prepended`・`inherited`・`method_added`・`const_added`・`const_missing` など、Ruby が暗黙に
  呼ぶ名前を `HOOK_METHOD_NAMES` に並べて断る。`inherited` も黙って無視していた
- `Range#last(n)`: 終わりが int64 の最小値で端を含まない Range（`a...-2**63`）も、終わりから 1 を引かずに空の配列を返す

## 入れなかったもの

- フックを呼ぶこと: `base` に渡すクラスの値が要る（別の PR で入れている途中）。`include` の位置でフックを呼ぶ形に読み替えれば書けるので、
  クラスの値が入った後の候補
- `transform_values!` のブロックが、いま渡されている組を消す形: CRuby 4.0.4 は8組までの表（`ar_general_foreach`）で、消した組のキーと値を
  書き戻す。`size` が中身より1つ少ない Hash が残り、大きい表では残らない。意味論の対象外にした
- 同じ Array の2つの組を見分けること: 組に番号を持たせれば書けるが、Hash の形と補題のほとんどが変わるので見合わない

## Spinel との差

逆順の範囲の端が U+0080〜U+00FF のとき、Spinel のメッセージは文字を1バイトにして範囲を書く（CRuby は書かない）。非公開の
Artifact「Spinel バグ報告の下書き」に足した。
