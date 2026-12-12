# Hash のメソッドに引数1つのブロックを渡す形

docs/decisions/2026-12-12-hash-one-param-block.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`eval_sendBlock`**・**`denote_sendBlock`** | 呼ぶ名前が `pairBlockName ps v f` になった（DenoteProof.lean。`denote_correct` の証明はそのまま通る） |
| **`blockO_congr`**・**`blockO_eventually`** | `blockO` の場合が1つ減ったので証明を短くした（主張は同じ） |
| **`hashBangSendO_congr`**・**`hashBangSendO_eventually`** | 足した `%map_assoc`・`%count_assoc` の場合（`hashIterO` と `hashAssocBlk` の補題で示す） |
| **`withPairName_eq`** | 評価器が `withPairName ps v f k`（替えないときは `f` をそのまま渡す）で書いた呼び出しは `k (pairBlockName ps v f)` と同じ（Eval.lean） |
| **`pairBlockName_ref`**・**`_range`**・**`_frange`**・**`_int`**・**`_float`**・**`_str`**・**`_obj`**・**`_of_ne`**・**`_of_fallback`**・**`_of_userBlockTarget`** | Hash でない受け手、引数が1つでないブロック、Enumerable の本体に渡す名前、ユーザー定義のメソッドでは名前を替えない |
| **`PairKeep`**（RubyMLemmas.lean） | `sendBlock_hash` に渡すブロックが名前を替えないことを表すクラス。引数が0個・2つ以上の `blockM` と、引数1つで `%each_assoc` のときのインスタンス |
| **Specs/HashOneParamBlock.lean** | tests/programs/hash_one_param_block.rb の全体の出力 |

## 主張の変更

凍結した定理の主張は変えていない。補助の補題の主張を3つ変えた（どれも `pairBlockName` を入れた `eval` の定義に合わせたもの）。

- `sendBlock_hash`（HashLemmas.lean）: 前提にインスタンス `[PairKeep blk f]` を足した（引数1つのブロックを `each` などに渡すと
  呼ぶ名前が替わるので、替わらないことを前提にした）。使っている所はどれも引数2つのブロックか `%each_assoc` で、インスタンスで満たす
- `topStep_of_blockSend`（SpecSupport.lean）: 前提 `h` の呼ぶ名前を `pairBlockName ps v f` にした（`bin/spinelean` が作る証明は
  `decide +kernel` で計算するので、生成物は変わらない）
- `eval_sendBlock`・`denote_sendBlock` は下のとおり`eval_sendBlock`・`denote_sendBlock`（評価の1段を書き下した等式）の右辺は、`eval` の定義に合わせて
呼ぶ名前を `pairBlockName ps v f` にした。

## 意味論の範囲

引数1つのブロックに値を2つ以上渡すと、最初の値を束縛する（今までは意味論の対象外）。引数1つのブロックを Hash の `each`・`each_pair`・
`map`・`count` に渡すと組の配列を渡す（`pairBlockName`）。Hash の `sum` は意味論の対象外。
テストプログラム tests/programs/hash_one_param_block.rb。

## 信頼する基盤

`harness/ast.rb` の `&:sym` の読み替え（信頼する基盤）を1か所変えた。これまでは「引数1つのブロックに値を2つ以上渡す形は意味論の
対象外」（`blockO`）に頼って、Hash の `select(&:sym)`・`filter`・`reject`（キーと値を分けて渡し、CRuby は値を sym の引数にする）で
答えを出さないようにしていた。`blockO` が1つ目の値を受け取るようになったので、この3つでは受け手を
`(%symN = x).is_a?(Hash) ? %symN.%sym_hash_two : %symN` にし、Hash なら意味論にないメソッドで対象外にする（`SYM_BLOCK_HASH_TWO`）。
select!・filter!・reject!・keep_if・delete_if も同じく2つ渡すが、`&:sym` を読む SYM_BLOCK_ONE に無いので今は Proc を渡す形で対象外。SYM_BLOCK_ONE に足しても守られるよう `SYM_BLOCK_HASH_TWO` に並べ、sym-block-check に8つとも足した。`make check` の sym-block-check がこの形の違いを見つけた。生成物は FromRuby/SymbolBlock.lean が変わった（仕様の証明はそのまま通る）。
