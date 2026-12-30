# 2026-12-30 書き換えが足す関数の名前の重なり

main の全体チェックで、`struct-base-check` が失敗した。PR #633（[2026-12-29-mark-stops.md](2026-12-29-mark-stops.md)）からの誤り。
意味論（Eval.lean）は変えない。

## 直したこと

`ValueIvarPass` は、String・Array・Hash・Struct の値のインスタンス変数を引く関数を `__sr_slot(o)` という名前で足していた。
Struct と Data の代わりのクラス（`harness/library_sources/core_struct.rb`・`core_data.rb`）も、メンバーの番号を返す `__sr_slot(k)` を持つ。
Struct をクラスに書き換えたファイルでは、`instance_variable_get` があると、表を足していないのに「もう足した」と読み違え、
定義のない関数を呼んで、対象外で止まっていた。ValueIvarPass の関数の名前を `__sr_ivar_row` に変えた。

## 検査

- PR の検査で見つからなかったのは、`struct-base-check` が書き換えたファイルを10本に1本だけ動かしていたため。どのファイルが当たるかは並びで
  変わる。全部でも 632 本、約 50 秒（ほかの検査と同時に流したとき）なので、全部動かす
- `harness/pr_checks.rb`: `source_rewrite_value_ivars.rb`・`source_rewrite_reflection.rb`・`source_rewrite_ivar_lists.rb` を変えたときも
  `struct-base-check` を流す
- 止まっていた形を `harness/rewrite_found.rb` に足した
