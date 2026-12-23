# 名前の表を数値の鍵で引く

docs/decisions/2026-12-23-builtin-table-keys.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`builtinEnumTarget?_eq`** | 数値の鍵で引く `builtinEnumTarget?` は、名前を文字列で比べて引くのと同じ結果を返す（`BuiltinIndex.lean`） |
| **`topNameOk_eq`** | 数値の鍵で比べる `topNameOk` は、`topReservedNames.contains` で調べるのと同じ（`BuiltinIndex.lean`） |
| `builtinKeys_eq`・`topReservedKeys_eq` | マクロが作った鍵の並びが、表の名前の鍵と一致する |
| `strKey_inj`・`strKey_beq` | 鍵が等しいことと文字列が等しいことは同じ（`StrKey.lean`） |

## 主張の変更

変えていない。`builtinEnumTarget?` と `topNameOk` は定義の書き方だけを変え、前と同じ関数であることを上の定理で示した。

## 意味論の範囲

変わらない。

## 信頼する基盤

変わらない。鍵の並びはマクロが作るが、表と一致することをカーネルが確かめる。`kernel_rfl` と `mkStringLitNeProof` が作る証明の項も
カーネルが確かめる。使う公理は `propext`・`Classical.choice`・`Quot.sound` だけで、`native_decide` は使っていない。
