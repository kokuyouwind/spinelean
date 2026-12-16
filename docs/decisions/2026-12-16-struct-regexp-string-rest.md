# Struct の dig・===・Enumerator、Regexp のブロックつき match・~・timeout、String のブロックなしの each_line（2026-12-16）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Struct・Regexp・String の「未・一部」から選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。
評価器の規則は変えず、メソッドの表（Struct・Regexp・String の Enumerator を作るもの）と、Enumerable の `each_slice`・`each_cons` の本体だけを直した。

## 足すもの

| 呼び出し | 意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `s.dig(k, *rest)`（Struct） | `k` で選んだメンバー（メンバーにない名前・範囲の外の Integer は nil）。残りがあれば、nil なら nil、ほかは `v.dig(残り)`。残りは3つまで（4つ以上・0個は意味論の対象外） | `rb_struct_dig` → `rb_obj_dig`・`rb_struct_lookup` |
| `s === x`（Struct） | `s == x`（`all?(pat)`・`any?(pat)`・`grep(pat)`・`slice_before(pat)` などのパターンにも効く） | Object#===（`rb_equal`） |
| Struct のブロックなしの `each_slice(n)`・`each_cons(n)`・`map`・`each_with_object(m)` など | ほかの組み込みのクラスと同じく、名前と引数を覚えた Enumerator（`enumrWrapM`） | `RETURN_SIZED_ENUMERATOR` |
| Struct の `each_slice(n) { }`・`each_cons(n) { }` | 要素を n 個ずつ・n 個の窓で渡して self を返す。`size` を呼ぶ（下） | `enum_each_slice`・`enum_each_cons` |
| Struct の `cycle`・`lazy` | Set と同じ（`enumCycleE`、`lazyEE` の元に Struct を足した） | `enum_cycle`・`enumerable_lazy` |
| `re.match(s, pos) { |m| ... }` | 当たれば MatchData をブロックに渡してその値、当たらなければ nil（ブロックを呼ばない） | `rb_reg_match_m` |
| `~re` | nil（下） | `rb_reg_match2` |
| `re.timeout` | nil（下） | `rb_reg_timeout_get` |
| `s.each_line(sep)`・`s.each_line`（ブロックなし） | `each_line` と区切りを覚えた Enumerator。区切りを省いたら `"\n"`。`size` は nil。書き換えできる String なら参照を覚え、回すときの中身を読む | `rb_str_each_line` の `RETURN_SIZED_ENUMERATOR`（大きさの関数なし）。回すと `rb_str_enumerate_lines` がそのときの中身の複製を読む |

### size を定義するクラスの each_slice・each_cons

前は、`size` を定義するクラス（Struct と、`size` を定義して Enumerable を include したクラス）の `each_slice`・`each_cons` を意味論の対象外にしていた
（CRuby はブロックありでも `size` を呼ぶので、利用者が書き換えた `size` が見える）。CRuby 4.0.4 の enum.c を読んで、呼んだ結果の使い方を写した:

- `each_slice(n)`（`limit_by_enum_size`）: `size` が Fixnum で n より小さければ、区切りの数を `size` にする（0 なら最後に1回だけ渡す）
- `each_cons(n)`（`enum_size_over_p`）: `size` が Fixnum で n より小さければ、`each` を呼ばずに self を返す

負の Fixnum は `FIX2ULONG` で大きな数になるので制限しない。Fixnum でない値（nil・Float・2^62 以上）も制限しない。Struct の `size` はメンバーの数で、
`each` が渡す数と同じなので、結果は `size` を呼ばない形と同じになる。

### `~re` と timeout

`~re` は `$_`（`gets` などが書く、メソッドの呼び出しごとの変数）と照合する。spinelean の Ruby は `$_` を読み書きできず（`harness/ast.rb` が `$_` と
引数なしの `print` を読まない）、`gets` もないので、`$_` はいつも nil で、CRuby の `~re` は `$~` を nil にして nil を返す。`$~` を読むスコープ
（`re_reads?`）の `~` は `harness/ast.rb` が読まない（受け手の型がわからず Integer の `~` と区別できないので、名前で断る）。

`timeout` は `Regexp.new(src, timeout: t)` で決めた時間で、リテラルの正規表現は nil。spinelean の Ruby は `Regexp.new` を読まないので、いつも nil。

## 入れなかったもの

- Struct の `sort { |v| v }`: Array と同じく対象外のまま（qsort の比較の順しだい）
- Struct の `dig` の 4つ以上の残りの引数（意味論のメソッドは可変長の引数を持たない。`variadicArityTag`）、Float・nil を添字にする `dig`
- ブロックつきの `String#match`（`"s".match(re) { }`）: 組み込みの String のブロックつきのメソッドに入れていない（意味論の対象外のまま）

## Spinel との違い

`S.new(nil, 3).dig(:a, :b)` は、CRuby では nil だが Spinel（固定版）は NoMethodError（undefined method 'dig' for nil）。途中の値が nil なら止める
`rb_obj_dig` の手順がない。Hash の `{a: nil}.dig(:a, :b)` は Spinel も nil。非公開の Artifact「Spinel バグ報告の下書き」に足した。
回帰は tests/programs/struct_dig_spinel_bugs.rb。

## 確かめたこと

テストプログラム tests/programs/struct_dig_pattern.rb・regexp_match_block.rb・string_each_line_enum.rb（Spinel の出力が CRuby と同じ形だけ）で
CRuby・Spinel・意味論を比べる。
