# 実行時に決まる名前とクラスの呼び出しを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-reflection-calls.md](../../decisions/2026-12-27-reflection-calls.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

読む前の書き換えに `KindPass`・`ClassTextPass` を足し、`ListPass`（`ListValues`）・`ReflectionPass`・`IvarListPass`・`DefinedPass`・`ObjectIdPass`・
`ConstantLookupPass`・`LiteralValuePass`・`RespondPass` の範囲を広げた。信頼するのは次の判定。

- `x.is_a?(k)` が `k === x` と同じ答えになること（`===`・`is_a?`・`class` を定義し直したファイルは読まない）
- `puts`・`p`・`print`・`join`・式展開・配列と Hash の `inspect` が、中身の `to_s`・`inspect` を呼ぶ順と回数（`ClassTextPass#helper_text`）
- クラスのメソッドの一覧を、文面から作った写しに CRuby で尋ねた答えと、その問いが動きうる間に表が変わらないという判定（`ListValues#runs`）
- クラス自身の変数に値を入れるところが文面から全部わかるという判定（`DefinedPass#class_ivar`）
- `id = a.object_id` の代入が、比べる前に必ず動いているという判定（`ObjectIdPass#ran?`）
- `p a, b` の後の引数が前の引数の値を変えないという判定（`ShownFormPass#change?`。値を変えないと言えるものだけを並べ、ほかは引数を先に変数へ入れる）

確かめているのは `harness/reflection_call_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
