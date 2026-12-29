# Array と Hash の残りの形

docs/decisions/2026-12-29-array-hash-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/SeatRows.program_output` | tests/programs/seat_rows.rb の全体の出力（bin/spinelean が作る） |
| `Specs/SeatRows.array_new_run`・`seats_body` | n が動かすまで決まらない `Array.new(n)` は、`arrayNew1O` の計算になる |
| `Specs/SeatRows.seats_count` | 0 以上 2^30 以下の任意の `n` で、`Array.new(n)` は nil が `n` 個並んだ新しい配列を作る |
| `Specs/SeatRows.seats_negative` | int64 に収まる任意の負の `n` で、ArgumentError（negative array size）になる |
| `Specs/SeatRows.seats_copy` | 任意の配列を渡すと、同じ中身の新しい配列を作る（元の配列は変えない） |
| `Specs/SeatRows.seats_string` | 任意の String を渡すと TypeError になる |
| `arr_delete_mark_int_run`（ShiftUniqLemmas.lean） | Integer の配列の `%delete_mark(n)` は、要素になければ印を返す `delete(n)` |

`DenoteProof.lean` に、`==` の途中で配列が変わる検索（`arrLiveRun_tame`・`arrLiveAssoc_tame`・`arrLiveDelete_tame`）と、ブロックつきの `product`
（`rowsBlock_congr`・`rowsBlock_eventually`）の補題を足した。

## 主張の変更

凍結した主張と、公開している仕様の主張は変えていない。検索の内部の補題（`nestFindRun_tame`・`arrDeleteRun_tame`・`arrSearchRun_tame`）は、定義に引数が
増えたので、その引数についても成り立つ形にした。

## 意味論の範囲

- Array と Hash の、型か数の合わない引数の例外（表にないクラスの値、3つ以上の引数を含む）と、`/`・`%`・`<`・`>>` などの持たない演算子の NoMethodError
- 凍結した Array と Hash の、FrozenError と引数の例外の順。`fill` はブロックつきも同じ順
- `Array.new(x)`・`Array.new(x, v)` の、動かすまで決まらない x。2^30 を超える長さは対象外、CRuby の上限を超えれば ArgumentError
- `fill` に渡す Range の端の変換と、上限を超える長さ
- 自作の `==` が、探している配列を書き換えるときの `include?`・`index`・`rindex`・`count`・`delete`・`assoc`・`rassoc`・`any?(x)` など
- `zip` の相手（Range・Hash・Enumerator・Enumerable のオブジェクト）とブロック、3つ以上の引数
- `inject`・`reduce` の、演算子の名前だけを渡す形と、初めの値と名前を渡す形
- `fetch`・`product` のブロック。Hash の `each_pair`・`each_key`・`each_value`・`map` が返す Enumerator
- Regexp の `match`・`match?` は、位置が `long` に入らなければ、対象の文字列を見る前に RangeError にする
- `combination`・`repeated_combination` の Enumerator は、整数にする前の引数を覚える
- 新しく対象外にした形: 位置の引数に、表にないクラスの値か MatchData を渡す形

## 信頼する基盤

- `harness/ast.rb`: リテラルでない `Array.new(x)` を `%array_new`、`Array.new(x, v)` の長さを `%array_size` で読む。`Array.new([…]) { }` は配列の
  写しだけにする。`fetch` と `product` をブロックつきで読む。凍結を先に調べる印を `fill` には付けない
- `harness/ast_implicit.rb`: `%array_new` を `%array_size` と同じに扱う
- `harness/source_rewrite_forms.rb`: `fetch` の書き換えで、整数でない位置は組み込みの `fetch` に渡す（前は対象外で止めていた）
- `harness/source_rewrite_unused_blocks.rb`（`CountedBlockPass`）: 引数の数でブロックを使わないと決まる `inject(1, :+) { }`・`count(1) { }`・`entries { }` から、
  ブロックを外す
- `harness/source_rewrite_marshal.rb`: 変数などに `+s` を使うファイルでは、文字列リテラルを `+"…"` に書き換えない
- 使われていない `implicitOperators` を意味論から消した
- 検査: `array-hash-rest-check`（`harness/array_hash_rest_check.rb`）
