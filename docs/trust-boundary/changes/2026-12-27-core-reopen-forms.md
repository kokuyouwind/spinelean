# 組み込みのクラスの開き直しをさらに読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-core-reopen-forms.md](../../decisions/2026-12-27-core-reopen-forms.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`VolumeCeiling.capped_call`** | 定数 `CEILING` が 100 なら、`Integer.capped(n)` はどんな整数 n でも `min n 100` を返し、状態を変えない |
| **`VolumeCeiling.volume_call`** | `volume(n)` の結果は、どんな整数 n でも 100 を超えない |
| `VolumeCeiling.program_output` | tests/programs/volume_ceiling.rb の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

読む前の書き換えに `CoreMakerPass`・`CoreConstantPass`・`ErrorInitPass`・`LiteralSendPass`・`CoreMixinPass`・`EmptyReopenPass` を足し、`CorePass` の範囲を広げた。
信頼するのは次の判定。

- 組み込みの操作が例外を作るとき、文面1つで `initialize` を呼ぶこと。呼ばないのは KeyError・NameError とその下のクラスだけであること
- 捕まえられずに終わる例外がないと言う判定（`CoreFacts#all_caught?`）。例外を投げないとみなす組み込みのメソッドの一覧（`TAME`）を含む
- `p`・`puts`・式展開・`join`・`String()` が中で呼ぶ `inspect` と `to_s` を、書き出した関数が同じ順で呼ぶこと。わからない値では対象外で止まる
- `dup`・`merge`・`compact` のうち、CRuby がインスタンス変数を写すもの
- クラスを値として使うところがないと言う判定（`CoreSingletonPass#class_values?`）

確かめているのは `harness/core_reopen_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
