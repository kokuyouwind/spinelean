# オブジェクトを inspect・sort・Hash のキーに使う

docs/decisions/2026-12-26-object-order.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`over_call`** | `over?(text, limit)`（中は `text <=> limit`）は、どの文字列と上限でも、文字の数が上限を超えるときだけ真で、状態を変えない。`Limit` の `<=>` を呼んで符号を逆にする（Specs/TextLimit.lean、CRuby モード。Spinel モードでは対象外） |
| `sortAnyO_tame`・`pickAnyO`・`strCmpO_tame` など | 並べ替えの手順は、比べる手続きの結果が fuel を増やして落ち着けば、同じ値に落ち着く（DenoteProof.lean） |
| `blkSignO_pure` | いつも同じ値を返すブロックの比べ方は、状態を変えない（SortBlockLemmas.lean） |
| `dispatch_minmax_own`・`evalSend_nil_spinel` | `min`・`max` が値だけから決まる配列は、Spinel モードの `minmax` でも要素の `<=>` を呼ばない（ArrMinmaxFlatLemmas.lean） |
| `convO_enumr_as` | Enumerator の書き方の印は、`@%as` を書くだけで、同じ番地を返す（EnumNextLemmas.lean） |

`Tame`（DenoteProof.lean）の定義を、「呼んだ組の有限の列」から「fuel を増やす列で落ち着くこと」に変えた。比べた結果で次に呼ぶものが変わる手順も
同じ形で書けるようにするため。証明の中だけで使う述語で、`denote_correct`・`runDenote_correct` の主張は変えていない。

## 主張の変更

主要定理の主張は変えていない。前提を足したものもない。次の2つの補題は、等しい先を、対象外で止めていた場合も含む形に広げた。

- **`dispatch_array_cmp`**（HeapLemmas.lean）
  - 前: `dispatch call (.ref "Array" a) f vs c st = arraySendO c.mode a f vs st`
  - 後: `… = aryOrderO c.mode (call を c で動かすもの) a f vs (arraySendO c.mode a f vs st) st`
  - 理由: 配列の中に比べ方が値だけから決まらない要素があると、前は対象外で止まり、今は `<=>` を順に呼ぶ。`arraySendO` の結果が値か例外のときは、
    `aryOrderO_ok`・`aryOrderO_exc` から前の主張がそのまま出る。違うのは、前の右辺が対象外だった場合だけ
- **`dispatch_cmp`**（RubyMLemmas.lean）
  - 前: `dispatch call v "<=>" [w] c st = liftE st (spaceship c.mode v w)`
  - 後: v が文字列で w がユーザーのクラスのオブジェクトなら `strCmpO …`、ほかは前と同じ
  - 理由: `"a" <=> obj` は、前は対象外で止まり、今は w の `to_str` か `<=>` を呼ぶ。w がユーザーのクラスのオブジェクトでない場合の前の主張は、
    `dispatch_cmp_prim` として残した（使っていた証明はこちらを使う）

## 意味論の範囲

- 並べ替えと `min`・`max`・`minmax`・配列どうしの `<=>`・`min_by` などは、`<=>` とブロックを決まった順に呼ぶ。CRuby モードの3つ以上の並べ替えで、
  結果が呼ぶ順によるものは対象外（順が libc で変わる）。`min`・`max`・`minmax` の比べる向きと順は、モードごとに CRuby・Spinel に合わせた
- 配列と Hash の `inspect`・`to_s`・式展開が要素の `inspect` を呼ぶ。Enumerator の `inspect`
- `join` は、クラス・正規表現・例外など `to_s` が定まるオブジェクトをつなぐ。自作の `to_s` を持つクラスは対象外のまま
- `dig` が続きの値の `dig` を呼ぶ。`(1..2).cover?(Rational)`。`"a" <=> obj`
- `with_index(nil)`、`chomp(nil)`、`byteslice(範囲)`、非 ASCII の `byteindex`・`byterindex`、`raise C, nil`、使わないブロックを渡した String のメソッド、
  比べられない値の `between?`・`clamp`、バイト列の `dump`・`byteindex`・`strip!`、凍結した String・Array・Hash の `replace`、`size` が nil の Enumerator
- 直した誤り: Enumerable の `sum` が Float の誤差を補わず、`Array#sum` と最後の桁が違った。Spinel モードの配列の `min`・`max`・`minmax` が、
  `<=>` を CRuby の向きで呼んでいた。Spinel モードのバイト列の `byteslice(範囲)` が、2^63 で止まるはずの範囲に値を返した

テストは object_order.rb、object_containers.rb、late_string_edges.rb、text_limit.rb と `make object-order-check`。

## 信頼する基盤

- `harness/ast.rb`・`harness/ast_block_twin.rb`: `inspect` を定義したクラスがあるファイルで、`x.inspect`・`x.to_s`・`"#{x}"` を、x が配列か Hash なら
  `nil.%conv("%inspect", x)`、ほかは元の呼び出し、の形に読む。同じ形に読まないファイルでは、要素の `inspect` が要るところで対象外のまま止まる
- `harness/ast.rb` の `keyed_classes`: 作ったオブジェクトをそのままキーや Set の要素に書いたクラス（引数をそのまま Set に渡す自作の `add` に渡したものも）をヒープに置く。置かないと、同じ中身の
  別のオブジェクトを区別できず、対象外で止まる
- Spinel の並べ替えの手順（固定したコミットのマージソート）を `sortAnyO` に写した。`docs/trust-boundary.md` に1行足した
