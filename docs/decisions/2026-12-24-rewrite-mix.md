# 書き換えが重なるプログラムの差分テスト（2026-12-24）

## 決めたこと

読む前の[書き換え](2026-12-23-source-rewrite.md)は、段ごとのランダム検査で、書き換えの前後を CRuby で比べてきた。段ごとの検査では、次の2つが見つからない。

- いくつかの書き換えが同じプログラムに重なったときの誤り
- 書き換えなかった形を、読む側（`harness/ast.rb`）が読み違える誤り

そこで `harness/rewrite_mix_check.rb`（`make check` の `rewrite-mix-check`）を足し、CRuby と意味論の結果を直接比べる。`Eval.lean` は変えない。

| 作り方 | 既定の本数 | 比べられる割合 |
| --- | --- | --- |
| 小さいクラスの木に、27 種類の書き方から2〜4種類を混ぜる | 400 | 約2割 |
| `tests/programs` の2〜3本をつなげる。半分では、後ろのプログラムのクラスとメソッドの名前を、先頭のプログラムのものに替える | 100 | 約9割 |

読めないものと、意味論の対象外で止まるものは飛ばす。比べられたものが少なすぎれば失敗にする。見つけた誤りのいちばん小さい形も、毎回比べる。

書き換えは、ファイルのどこかにある書き方を見て、使うかどうかを決める。つなげたプログラムは、この判断を離れた所の書き方で変える。
今回の誤りの多くは、つなげたほうで見つかった。

## 見つけた誤り

| 形 | 前の結果 | 直した後 |
| --- | --- | --- |
| 引数のない `private` の後ろか、`private def` で書いた `method_missing` | 作った `def` も private になり、呼び出しが NoMethodError。`private def` は読めなかった | 読む。作る `def` をクラスの本体の先頭に置く |
| `undef` した名前を、下のクラスでもう一度 `undef_method` | 何も起きない（Ruby は NameError） | 読まない。`undef` した名前の `alias`・`private :f` も読まない |
| `class T` の後の `class T < Array`（上のクラスが違う） | はじめから Array の子クラスとして動く（Ruby は TypeError） | ファイルを書き換えない。読む側が断る |
| `class A < Array` を使った後で、`class A` を開き直す | 後で足したメソッドを持つ、別のクラスになる | 読まない |
| `Object.new` かクラスの入れ子があるファイルで、`rescue => e` の `e` と同じ名前の変数を `puts e` する | 例外でない値にも `message` を呼び、NoMethodError | メソッドごとに変数を分ける。両方の値が入る変数は、実行時に分ける |
| ブロックを Proc のまま持つ `each(&block)` を回す `to_enum` | 空の Enumerator になる | 意味論の対象外で止まる |
| `class A < A` | 読む途中で落ちる | 読まない |
| モジュールを `include` して開き直した Struct で、モジュールの定数を使う | 読む途中で落ちる | 読む |
| `Enumerator` を使うファイルの、ラムダの中の `return x` | 読む途中で落ちる | 読む |

`eval` のように文面から決まらない形は、これまでどおり読まない。

## 残した誤り

定義していないクラスの `L.new` は、例外のクラス（NameError）は合うが、メッセージが `uninitialized constant (L#initialize)` になる。Ruby は `uninitialized constant L`。
直すには `Eval.lean` を変える必要があるので、ここでは直さない。

## 確かめ方

- `harness/rewrite_mix_check.rb` を、シードを替えて混ぜたもの約 7,500 本と、つなげたもの約 1,700 本で流し、違いがないこと
- 直す前後に、同じ作り方で Spinel のテストと `tests/programs` をつなげた約 2.4 万本を流した。直した後の 14,500 本で残った違い8件は、
  名前を替えたせいの無限再帰7件と、`Array#[]` を定義し直して CRuby の例外の表示が壊れたもの1件
- Spinel のテスト 16,992 本の読み方を main と比べた。変わったのは `to_enum_guard_block_pass.rb` の1本だけで、結果は前と同じ
- `tests/programs/rewrite_mix_forms.rb`・`struct_reopen_module_constant.rb`
