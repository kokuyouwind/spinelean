# モジュールを値として使う形を読む（2026-12-25）

## 決めたこと

Spinel のテストのうち 542 本が、モジュールを変数や配列に入れる形・引数に渡す形を含み、うち 69 本はそれだけで読めなかった。
意味論のクラスの値（`%class_const`）はクラスの名前だけを持つので、`Eval.lean` を変えずに、読む前の書き換えで読む。

| 書き方 | 読み方 |
| --- | --- |
| `x = Json; x.load(s)`（`Json` は include・extend・prepend に使わないモジュール） | `module Json` を `class Json` にする |
| `xs.grep(Comparable)`・`k = Enumerable` | `Comparable__sr_v`。`harness/ast.rb` が、その名前のクラスの値に読む |
| `x.class` | `__sr_class_of(x)`。x がモジュールの値なら `Module` を返す |
| `x.class == Module` | `Module__sr_v` と比べる |
| `e.message` | `for class Json` を `for module Json` に戻す |
| `x < y`・`x <=> y` | x がクラスの値なら、対象外で止める。クラスにしたモジュールは Object の子になり、答えが変わるため |

書き換えは `harness/source_rewrite_module_values.rb`。`M === x`・`when M`・`x.is_a?(M)`・`C.include?(M)` は、前からそのまま読めるので触らない。

### 読まないもの

- include・extend・prepend にも使うモジュール、`module_function` や `extend self` のあるモジュール、ほかのモジュールの中のモジュール
- `ancestors`・`superclass`・`instance_methods`・`new`・`respond_to?(:new)` など、モジュールとクラスで答えが違うものを聞くファイル
- `x.class` の値を `===` の左に置きうるファイル（`case y when k`・`grep(k)`）。意味論に `Module` というクラスはなく、`Module === x` に答えられない

## 直した誤り

`raise k, "x"` の k が例外クラスでないクラスの値のとき、CRuby は `TypeError`（exception class/object expected）にする。
`harness/ast.rb` は `raise k.new("x")` と読むので、`new` の引数の数が合わないときに `ArgumentError` になっていた。モジュールの値の検査で見つけたが、
クラスだけのファイルでも起きる、前からあった誤り。

- `harness/ast.rb`: 例外クラスでないクラスの値を使うファイルでは、変数の k を渡す `raise k, msg` を読まない
- `harness/source_rewrite_raised_values.rb`: k が例外クラスかを先に確かめる `raise(__sr_raised(k), msg)` にして読む。
  msg は文字列かローカル変数のときだけ（CRuby は msg を先に計算するため）

## 結果

[名前のない Struct と Data](2026-12-25-anonymous-records.md)の木と比べた。`module`・`Comparable`・`Enumerable`・`Kernel`・`raise` のどれかが
文面にある 4,105 本の、読んだ結果を比べた。ほかのファイルは、この変更が触る形を含まない。

- Spinel のテスト: 一致が 29 本増えた。途中で意味論の対象外になるものが 12 本増えた。一致しなくなったものと、違う値は 0。
  前から対象外で止まっていた 1 本（`raise_class_value_with_message.rb`）は、読めないに変わった
- `harness/module_value_check.rb` を種を変えて 2,500 本流した。違いは 0。約 55% は読めない（読まない形をわざと混ぜている）
- 誤りやすい形を 65 本、手で書いて CRuby と比べた。`x.class` を `===` の左に置く形と、上の `raise` の誤りを見つけて直した
