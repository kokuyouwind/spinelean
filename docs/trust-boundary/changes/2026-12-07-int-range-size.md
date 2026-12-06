# 段階125: Integer の Range の size

docs/decisions/2026-12-07-int-range-size.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`dispatch_range_size`** | `(a..b).size`（`a...b` も）は、要素の数 `rangeSize a b x` がモードに収まれば、その数を返し状態を変えない（`RangeSizeLemmas.lean`） |
| `evalSend_range_size`・`rangeCountE_ok`・`rangeSize_eq` | 上の部品（`size` は `count` と同じ `rangeCountE`、`rangeSize a b x = max (最後の要素 - a + 1) 0`） |
| **`enumr_size_range`** | Range の `each`・`map`・`select` などの Enumerator の `size` は、受け手の Range の要素の数 |
| **`range_each_slice_enumr`** | ブロックなしの `(lo..up).each_slice(n)`（`0 < n < 2^62`）は、受け手の Range と `each_slice` と `n` を覚えた Enumerator をヒープの末尾に作る |
| **`enumr_slice_size_range`** | その Enumerator の `size` は、要素の数を `n` で割って切り上げた数 |
| `enumrRecvSizeE_range`・`builtinEnumTarget_rangeEachSlice` | 上の補題の部品 |
| **`Specs.IntRangeSizeSpec.span_call`**・**`gap_call`** | `(a..b).size` は `max (b - a + 1) 0`、`(a...b).size` は `max (b - a) 0`（`tests/programs/int_range_size_spec.rb`、`|a|`・`|b|` が `2^61` 未満） |
| **`Specs.IntRangeSizeSpec.groups_call`** | `(1..n).each_slice(w).size` は `(max n 0 + w - 1) / w`（`n`・`w` が `2^61` 未満、`0 < w`） |

## 主張の変更

凍結した主張・既存の補題の主張は変えていない。`enumrRecvSizeE`・`rangeRevSizeE` の定義を変えた（Range の受け手で、端がどちらも
Integer なら `count` を呼んでいた回り道 `enumrRangeSizeE` を消し、受け手の `size` をそのまま呼ぶ）が、これらを開く既存の補題は
Array・Enumerator の受け手のものだけで、主張は同じ。

## 意味論の範囲

- 端がどちらも Integer の Range の `size`（それまでは意味論の対象外）。`count` と同じ `rangeCountE` で、Spinel モードで int64 を越える
  数は対象外
- テストプログラム: `int_range_size.rb`（CRuby・Spinel・意味論で一致）、`int_range_size_spec.rb`
