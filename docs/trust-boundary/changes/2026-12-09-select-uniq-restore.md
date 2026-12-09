# select・uniq を break・例外で抜けたあとも Hash に新しいキーを足せる仕様の例

docs/decisions/2026-12-09-select-uniq-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashEwoSelectUniqRestore.select_break_add_call`** | Hash の `each_with_object` の Enumerator の `select` のブロックを `break` で抜けたあとの `h[k] = 0` は RuntimeError にならない。抜けなければ結果の中身は値が `k` より大きい組（`tests/programs/hash_ewo_select_uniq_restore.rb`） |
| **`Specs.HashEwoSelectUniqRestore.select_raise_add_call`** | 同じく `raise` で抜けて `rescue` したあと |
| **`Specs.HashEwoSelectUniqRestore.uniq_break_add_call`** | `uniq` のブロックを `break` で抜けたあと。抜けなければ結果の長さはキーが `k` より大きいかどうかで分けた種類の数 |
| **`Specs.HashEwoSelectUniqRestore.uniq_raise_add_call`** | 同じく `raise` で抜けて `rescue` したあと |
| **`Specs.HashEwoSelectUniqRestore.selected_set_hash`** | 集めた組の配列の中身（`PairsAt`）は、それより前の Hash の番地への書き込みで崩れない |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_select_uniq_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。
