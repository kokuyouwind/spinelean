# 組み込みのクラスの開き直しと継承の残りを、もう一度減らす（2026-12-30）

Spinel のテストで読めないもののうち、組み込みのクラスの開き直し・継承だけが理由のもの（207 本）を減らした。
読む側だけを直し、`Eval.lean` と定理の主張は変えない。あきらめる条件を1つずつ無視して動かし、一致まで届くものを先に数えてから、
その条件を「定義し直したメソッドが中で呼ばれないとわかる形」に狭めた。残りの理由が1本ずつに分かれたところで区切った。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| `respond_to?(:"acts_like_#{x}?")` など、計算した名前で呼ぶ形 | 名前を求めたところで、足した名前と同じなら対象外で止める。印は引数の側に置くので、受け手の求め方は変わらない |
| 引数のない演算子（`-@`・`+@`・`~`）の定義し直し | ほかの演算子と同じに、呼び分ける関数にする |
| トップレベルの def と、開いたクラスの同じ名前のメソッド | レシーバのない呼び出しがクラスの外にしかなければ、別々に扱う |
| 1つのモジュールを、いくつもの組み込みのクラスに include する形 | どのクラスでも本体が同じ文面になるものだけ。親子のクラスと、モジュールへの include は、2度目の include が効かないことがあるので読まない |
| `Array` と `Hash` のように関わりのないクラスで、呼び出しの後に同じ名前を足す形 | 定義がすんだかを見る変数で呼び分ける |
| 組み込みを開くファイルの `instance_eval`・`instance_exec` | ブロックの中で、足した名前を self に呼ばず、インスタンス変数にも触らないもの |
| Object の `methods`・`singleton_methods` の定義し直し | ふつうの名前と同じに扱う。文字列の途中にあるだけの語（`"no methods"`）では、読むのをやめない |
| Object の `respond_to?`・`instance_variables`、値の `new`・`name` の定義し直し | 組み込みがその値に聞かないか、聞いても答えのほかに何も変えないとわかるもの |
| 組み込みを継承したクラスの `new(k: v)` で、initialize がキーワードを取らないもの | 最後の引数の Hash として渡す |
| `private`・`public` を Object や Comparable に書く形、もともと private な名前の定義し直し | どこからも呼ばないなら読む |

効果（main と比べた数、足したテストを除く）: 読めない → 一致 31 本、読めない → 対象外 5 本。違う値と、一致からの後退は 0 本。

main に前からあった誤りを3つ直した。`Data` の値が自分で持つ `to_h` などより、Object に足した同じ名前のメソッドを先に呼んでいた。
開いたクラスのメソッドの中の `self.puts(x)` のように、self を書いて private のメソッドを呼ぶ形を NoMethodError にしていた（いまは読まない）。
後に書いた def を変数のように呼ぶと NameError になる形が、Proc などの `dup` のあるファイルでは NoMethodError になっていた（書き換えを混ぜる検査が見つけた）。

## 残り（どれも読まないか、対象外で止まる）

- `class Module`・`class Class` の組み込みのメソッド（`name`・`===`・`respond_to?`）の置き換え（5 本）
- 組み込みを継承したクラスのあるファイルの、計算した名前の `send` と `dup` の定義し直し（3 本）、`to_enum` のある Enumerable の定義（2 本）
- BasicObject を継承したクラスのあるファイル（4 本）、`protected`・`undef`・`super_method`・`define_method` のあるファイル（約 10 本）
- 1本ずつのもの（約 20 本）: 引数の数が合わない演算子の定義、`Enumerator.new` の置き換え、`Symbol#to_str`、`Range#===` の prepend と `case` など

## 検査

- `harness/core_reopen_check.rb --kind more`（`make check` の `core-reopen-check`）: 上の形のランダムなプログラムを、CRuby と意味論で比べる。
  種を変えて約9,000本を流し、違いは 0 本
- `tests/programs/` の `core_reopen_names_and_operators.rb`・`core_reopen_index_aliases.rb`・`core_reopen_shared_module.rb`・
  `core_reopen_instance_eval.rb`・`core_subclass_names.rb`・`early_name_beside_dup.rb`
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
