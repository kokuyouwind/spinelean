# モジュールの入れ子・include・開き直しを、書き換えて読む（2026-12-23）

## 決めたこと

[読む前の文面の書き換え](2026-12-23-source-rewrite.md)に、クラスとモジュールの形をそろえる段を足す。意味論（`Eval.lean`）は変えない。

| 段 | 元の形 | 書き換えた形 |
| --- | --- | --- |
| `NamespacePass` | `module M; class C; …; end; end` と `M::C`、`class A::B` | トップレベルの `class M__sr_C; …; end` と `M__sr_C` |
| `ReopenPass` | 同じクラス・モジュールを2回開く | 最初の定義に、あとの本体を移す |
| `ModulePass` | モジュールの中の `include`・`extend M`・`module_function`・`extend self`・`attr_reader`・`private` | クラスの側の `include`、`def self.f`、`def` |
| `HookPass` | `def self.included(base) = base.extend(K)` | `include M; extend M::K` |
| `AccessorPass` | `class << self` の中の `attr_accessor` | `def self.x` と `def self.__sr_set_x(v)` |
| `YieldPass` | モジュールのメソッドと `Enumerable` の `each` の `&b` | `yield` |
| `SelfStatePass` | クラス・モジュール自身の `@x` | グローバル変数 |

`harness/source_rewrite_namespaces.rb` に最初の2つ、`harness/source_rewrite_modules.rb` に残りを置く。

```ruby
module Geometry
  class Rect
    def area = @w * @h
  end

  def self.scale(r, k) = Rect.new(r.w * k, r.h * k)
end
```

これは次のように読む。Lean でのクラスの名前は `Geometry__sr_Rect` になる。

```ruby
module Geometry
  ; def self.scale(r, k) = Geometry__sr_Rect.new(r.w * k, r.h * k); end; class Geometry__sr_Rect
    def area = @w * @h
  end
```

`M::C` という名前のまま意味論の AST にしないのは、意味論の `ClassDef.ok` がクラスの名前を英数字と `_` に限っているため。
`Eval.lean` を変えられるときに `::` を許せば、`__sr_` を `::` に戻す手間がなくなる。

## 名前が見えるところ

`x.class`・`p x`・例外のメッセージのように、クラスの名前が文字列になるところは、`.gsub("__sr_", "::")` で元の名前に戻す。
戻せないところへクラスや例外が値として渡るファイルは書き換えない。捕まえなかった例外のクラスの名前は、実行結果を受けとる
`harness/runners.rb` が戻す。

## 数えてわかったこと

Spinel のテストで、この形を理由に読めないものを数えた（書き換える前。1本が複数の形を含む）。

| 形 | 本数 |
| --- | ---: |
| 同じクラスを2回定義する | 620 |
| モジュールの中のクラス | 418 |
| モジュールの中のモジュール | 313 |
| 組み込みのモジュールを開く | 203 |
| 同じモジュールを2回定義する | 184 |
| `self.included` | 143 |
| モジュールの中の `include` | 139 |
| モジュールのメソッドの `&block` | 116 |
| `class A::B` | 81 |
| `ffi_func` など | 77 |
| `class << self` の `attr_*` など | 73 |
| モジュールの関数の中の `@x` | 70 |
| `module_function` | 90 |
| モジュールの中の `initialize` | 51 |
| `extend` | 47 |
| `self.extended` | 46 |

これらの形だけが理由で読めないファイルは 264 本で、ほかは別の理由（引数の `*x`、組み込みのクラスを開く形、`Thread` など）も
一緒に持っている。書き換えで読めるようになる本数は、形の本数よりずっと少ない。

## 結果

`harness/coverage.rb spinel`、16,921 本。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 3297 | 3400 |
| 不一致 | 3 | 3 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 33 | 34 |
| 意味論の対象外 | 1809 | 1829 |
| 読めない | 11771 | 11647 |

新しく読めるようになった 124 本のうち 103 本が一致し、21 本が意味論の対象外で止まる。不一致の3本は前と同じファイル。
一致しなくなったのは `str_range_endpoints_root.rb` の1本で、文面は変わらず、意味論の実行が 40 秒ほどかかって計測の時間切れ（20 秒）になった。

表は標準入力と `ENV` を読む前の版で測った。それを取り込んだあとは、一致が 3,314 → 3,418 本、読めないものが 11,747 → 11,623 本（docs/coverage/spinel.md）。

## 書き換えないとき

- `const_get`・`constants`・`ancestors`・`instance_method`・`eval`・`Marshal` など、定数やメソッドを名前で引くもの・一覧にするものがある
- 参照の先が文面からたどれない定数、組み込みのクラスに足した定数
- 2回目の定義までの間に、そこで足す・置き換えるメソッドを使いうる文がある
- 本体の `@x` を読むクラスを継承している
- `&b` を値として使う、ブロックがあるかを調べる、値を渡さない・複数渡す `each`

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 3,069 本の前と後を CRuby で動かした。違うものが1本見つかり（`x.to_s.start_with?("#<M::C")`）、直したあと、この変更の段が文面を変える 478 本を動かし直して、全部同じだった。比べられないものが 19 本ある（動かすたびに結果が変わる、時間切れなど）。
- `tests/programs/` の `nested_modules.rb`・`module_forms.rb`・`rect_namespace.rb` で、CRuby・Spinel・意味論の一致を確かめた。

- `harness/namespace_check.rb`（`make check` の `namespace-check`）が、同じ名前の定数を入れ子・include・継承・トップレベルに重ねたランダムなプログラムで、書き換えの前後の値を比べる（[あとで見つけた食い違い](2026-12-23-constant-lookup.md)）。

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。

## 残したもの

| 理由 | 要るもの |
| --- | --- |
| モジュールのメソッドの `&blk` を値として使う形、モジュールの `initialize`・`attr_writer` | `Eval.lean` の `moduleOk` を広げる |
| メソッドを持つ例外クラス（この理由だけの 53 本） | `Eval.lean` の変更。いまは例外クラスの本体は空だけ |
| `self.included`・`self.extended`・`self.inherited` が `extend` 以外のことをする形 | フックを実際に呼ぶ意味論。`Eval.lean` の変更が要る |
| モジュール自身を値として使う形（`self` を渡す、変数に入れる） | モジュールの値。`Eval.lean` の変更が要る |
| 引数を取る・複数の値を渡す `each` と `Enumerable` | `Eval.lean` の変更 |
| `ffi_func` など | C の関数を意味論に入れる設計 |
| 組み込みのクラスを開く（この理由だけの 291 本）・継承する（109 本） | 呼び分ける関数に置き換えれば、`Eval.lean` を変えずに読める見込み |
