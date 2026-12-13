# RubyOS のファイルシステムの性質

docs/decisions/2026-12-13-rubyos-rubyfs.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`blocks_for_call`**・**`blocks_for_fits`** | `RubyFS.blocks_for(bytes)` は `(bytes + 4095)` を 4096 で床除算した値で、`bytes ≤ 4096 n < bytes + 4096`（Specs/RubyosRubyfs、tests/programs/rubyos_rubyfs.rb） |
| **`checksum_call`**・**`checksum_lt`** | `RubyFS.checksum(text)` は 32 ビットの FNV-1a で `0 ≤ sum < 2^32`（ASCII の文字列） |
| **`mark_table_call`** | `mark_table(block, value)` は表の `block` 番目を `value` にし、`@table_dirty` に印をつける。ほかの番地・定数は変えない |
| **`free_unclaimed_call`** | `free_unclaimed_blocks` は、どのファイルも持っていないデータ領域のブロックをすべて表で FREE にし、`@free_blocks` をその数にする |
| **`freeCount_eq_free_entries`** | ファイルが持つブロックの欄が FREE でなければ、`@free_blocks` は表で FREE のデータ領域のブロックの数 |
| `constGet_set_arr`・`constGet_set_fields`・`selfVal_of`・`fieldsGet_lt` ほか | 配列・インスタンス変数の書き換えで定数が変わらないことなど（同じファイル） |

## 主張の変更

変えていない。

## 意味論の範囲

- `evalSelf`: initialize の中の `self` は、`ctorKey` がヒープの番地 `.ref c a` を持つなら、それを返す（これまでは意味論の対象外）。
  Data のように値で持つクラスはこれまでどおり対象外。tests/programs/init_self_call.rb
- tests/programs/rubyos_rubyfs.rb・rubyos_rubyfs_disk.rb（RubyOS の lib/rubyfs.rb、MIT License）
