# Set のブロックなしの Enumerator を返す形と cycle・lazy（2026-12-16）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Set の「未・一部」から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。
Time・Complex・Rational・Math と、Hash のキーに配列を入れる変更は別のスレッドの範囲なので扱わない。意味論の根っこ（評価器の規則）は変えず、
Set の本体の表だけを直した。

## 足すもの

| 呼び出し | 意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `s.each_slice(n)`・`each_cons(n)`・`each_with_object(m)`・`min_by`・`max_by`（n つきも）・`map`・`select` など、ブロックなし | Array・Range・Hash と同じく、メソッドの名前と引数を覚えた Enumerator（`enumrWrapM`）。`to_a`・`first(k)`・`with_index`・`map` などで回せる | `RETURN_SIZED_ENUMERATOR` |
| `s.each_slice(n) { }`・`each_cons(n) { }` | 要素を n 個ずつ・n 個の窓で新しい配列で渡し、`s` を返す | `enum_each_slice`・`enum_each_cons` |
| `s.cycle`・`cycle(n)`（ブロックあり・なし） | Range・Hash と同じ本体（`enumCycleE`） | `enum_cycle` |
| `s.lazy` と、その段（`map`・`select`・`take` など） | Array・Range・Hash と同じ Lazy（`lazyEE` の元に Set を足した） | `enumerable_lazy` |

`each_slice`・`each_cons` は、クラスが `size` を定義するときは意味論の対象外にしていた（CRuby はブロックありでも `size` を呼ぶので、
利用者が書き換えた `size` が見える）。Set は組み込みで `size` を書き換えられない（`class Set` を開く書き方を `harness/ast.rb` が断る）ので、
Set だけ `sized = false`（ほかの表と同じ本体）にした。

## 入れなかったもの

- `Enumerator#inspect`・`size`: Array などと同じく意味論の対象外
- Set をレシーバにした `x.each_slice(n)` の `size`（`enum_each_slice_size`）: Enumerator の `size` が対象外のまま

## Spinel との違い

ブロックなしの `Set#map` を `with_index` に渡す形（`Set[1, 2, 3].map.with_index { |v, i| v * i }`）は、CRuby では `[0, 2, 6]` だが
Spinel（固定版）は LocalJumpError（no block given (yield)）。Array の `map.with_index` は動く。非公開の Artifact「Spinel バグ報告の下書き」に足した。
回帰は tests/programs/set_enumerators_spinel_bugs.rb。

## 確かめたこと

テストプログラム tests/programs/set_enumerators.rb（Spinel の出力が CRuby と同じ形だけ）で CRuby・Spinel・意味論を比べる。
