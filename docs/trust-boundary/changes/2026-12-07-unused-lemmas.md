# どこからも使われない補題を消す

公開前の整理（docs/decisions/2026-12-06-oss-cleanup.md の続き）。

## 補題と定理

次の 15 本を消した。どの定数の証明からも参照されず、リポジトリのどのファイルにも名前が出てこないもの
（rfl の補題を simp が使う場合は証明の項に残らないので、名前が文字として出てくるものは残した）。
利用者向けの道具（RubyMLemmas・SpecSupport・YieldProtocol・HeapLemmas・BuiltinLemmas など）と凍結した定理の入ったファイルは対象にしていない。

| 定理 | ファイル |
| --- | --- |
| `uniqL_short` | `SpinelSem/ArrayIndexLemmas.lean` |
| `invoke_end_of` | `SpinelSem/AseqSizeLemmas.lean` |
| `arr_chunk_y_yieldsK0` | `SpinelSem/ChunkEachLemmas.lean` |
| `builtinEnumTarget_enumrEntries` | `SpinelSem/EnumrSelectLemmas.lean` |
| `builtinEnumTarget_enumrFilter` | `SpinelSem/EnumrSelectLemmas.lean` |
| `builtinEnumTarget_enumrFindAll` | `SpinelSem/EnumrSelectLemmas.lean` |
| `table_call_home_ret` | `SpinelSem/ProcReturnLemmas.lean` |
| `slice_cond_run` | `SpinelSem/SliceEachLemmas.lean` |
| `adjAll_of_append_right` | `SpinelSem/SliceRunLemmas.lean` |
| `stop_vals` | `SpinelSem/StringRangeLemmas.lean` |
| `heap_set_head` | `SpinelSem/TallyGroupLemmas.lean` |
| `downto_enum_srcR` | `SpinelSem/WithIndexLemmas.lean` |
| `each_char_enum_srcR` | `SpinelSem/WithIndexLemmas.lean` |
| `times_enum_srcR` | `SpinelSem/WithIndexLemmas.lean` |
| `upto_enum_srcR` | `SpinelSem/WithIndexLemmas.lean` |

## 主張の変更

変えていない（消した補題はどの定理にも使われていない）。
