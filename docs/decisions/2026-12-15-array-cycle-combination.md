# Array の cycle・repeated_combination・repeated_permutation・to_h（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Array の「未」「一部」の項目から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に
従って決めた。CRuby 4.0.4 の array.c と同じ手順を写す。並行するスレッドが扱う `lazy` と `min_by(n)`・`max_by(n)` は入れない。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `cycle { }`・`cycle(n) { }` | n を省くか nil なら終わらない。n が 0 以下なら何もしないで nil。`while (len > 0 && (n < 0 \|\| 0 < n--))` のたびに、いまの長さまで前から要素を渡す（ブロックが伸ばした要素も渡す）。値は nil | `rb_ary_cycle` |
| `cycle`・`cycle(n)`（ブロックなし） | `cycle` と n を覚えた Enumerator（Range の `cycle` と同じ `enumrKinds` の項目） | `RETURN_SIZED_ENUMERATOR` |
| `combination(n)`・`permutation`・`permutation(n)`（ブロックなし） | n を覚えた Enumerator。`combination` は Enumerator を作る前に n を `NUM2LONG` で変換し、`permutation` は後 | `rb_ary_combination`・`rb_ary_permutation` |
| `repeated_combination(n)`（ブロックあり・なし） | 負なら渡さない、0 なら `[]`、1 ならいまの長さまで `[e]`、長さが 0 なら渡さない、そうでなければ写しから添字の広義増加列を辞書順に（`rcombinate0`）。self を返す。n は Enumerator を作る前に変換する | `rb_ary_repeated_combination` |
| `repeated_permutation(n)`（ブロックあり・なし） | 同じく、写しから添字の列を辞書順に全部（`rpermute0`）。Enumerator は n を調べる前 | `rb_ary_repeated_permutation` |
| `to_h`・`to_h { }` | 添字ごとに、いまの要素（ブロックがあればその値）が配列でなければ TypeError、長さが 2 でなければ ArgumentError（メッセージに添字を書く。Enumerable の `to_h` とは違う）。キーと値を新しい Hash に入れる | `rb_ary_to_h` |

Enumerator は Array の `cycle`・`combination`・`permutation`・`repeated_combination`・`repeated_permutation` を `enumrKinds` の最後に
足した（添字を使う補題があるので途中に入れない）。`permutation` の引数を省いたら nil を覚え、`permutation(nil)` と同じになる。

## 入れなかったもの

- Integer（`cycle` は nil も）でない n（`NUM2LONG` の変換）と、long に収まらない n（RangeError）
- `repeated_combination`・`repeated_permutation` で n が 2^24 を越えるもの（CRuby は添字の列を確保できれば進む）
- ブロックの値の `rb_yield_force_blockarg` が効く形（組み込みのメソッドへの `&` の Proc は意味論の対象外のまま）
- `to_h` の要素が `to_ary` を持つオブジェクト（`to_ary` は spinelean の予約名）

## Spinel との違い

Spinel（固定版）は、要素が String の配列のブロックつき `combination`・`permutation`・`repeated_combination`・`repeated_permutation` を
実行時に NoMethodError にする（要素が Integer・Float・Symbol・配列なら動き、ブロックなしの `to_a` も動く）。意味論は CRuby に合わせる。
下書きは非公開の Artifact「Spinel バグ報告の下書き」の reports/2026-12-15-array-comb-string-block.md（新しい束 T58）、回帰は
tests/programs/array_comb_str_spinel_bugs.rb。ほかに試した形（ブロックの中で配列を伸ばす `cycle`、break する `repeated_combination`、
`to_h` の例外のメッセージ）は CRuby と一致した。空の配列リテラルのブロックつき `to_h`（`[].to_h { |v| v }`）は Spinel が型を決められずに
断る（空のコレクションの型推論。束 T6 と同じ形）ので、ランダムな差分テストでは作らない。

## 確かめたこと

テストプログラム tests/programs/array_cycle_combination.rb と、ランダムな差分テスト harness/array_comb_check.rb（make check の
array-comb-check）で、CRuby・Spinel・意味論を比べる。
