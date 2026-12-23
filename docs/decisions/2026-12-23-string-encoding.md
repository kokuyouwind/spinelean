# ASCII だけの String の encoding（2026-12-23）

ユーザーの方針（対応範囲を広げる作業を並列で進める。2026-12-22。「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、
ASCII だけの String の `encoding` と、`StringIO#external_encoding`、定数 `Encoding::UTF_8` などを読めるようにした。
基準は CRuby 4.0.4 と Spinel 3e1072e301。

## 困っていたこと

意味論の String（`Value.str`）は中身だけを持つ。CRuby では、ASCII だけの同じ中身でも、リテラルは UTF-8、`1.to_s` は US-ASCII、
`String.new` は ASCII-8BIT で、`encoding` の答えが違う。区別できないので、ASCII だけの String の `encoding` は意味論の対象外だった。

## 調べたこと

- CRuby で US-ASCII になるのは、Integer・Float・nil・真偽値・Symbol の `to_s`、Symbol の `name`、`Integer#chr`（128 未満）、
  数だけの配列の `join`・`inspect`、クラスの名前など。`upcase`・`+`・`sub` などは受け手の encoding を保つ（`"" + 1.to_s` は UTF-8、
  `1.to_s + ""` は US-ASCII）。`"#{n}"` と `"a#{n}"` は UTF-8、`"#{n}#{n}"` は US-ASCII
- Spinel は US-ASCII を持たず、上のどれにも UTF-8 と答える。Spinel の docs/limitations.md に書いてある仕様差なので、バグの下書きは作らない
- ASCII だけの String どうしでは、`encoding` のほかに UTF-8 と US-ASCII の違いが見える操作はほとんどない

## 決めたこと

**区別は、読み込みのときに作り方をたどってつける。** `harness/string_encoding.rb` が、プログラムの文面から、`x.encoding` の x が
UTF-8・US-ASCII・ASCII-8BIT のどれかを調べる。言い切れたものだけ、`harness/ast.rb` が答えを添えて読む。

| Ruby | 読んだ形 |
| --- | --- |
| `s.encoding`（s が UTF-8 と言い切れる） | `s.is_a?(String) ? nil.%conv("%string_encoding", "UTF-8", s) : s.encoding` |
| `1.to_s.encoding` | `nil.%conv("%string_encoding", "US-ASCII", 1.to_s)` |
| `x.to_s.encoding`（x の種類が実行時に決まる） | `nil.%conv("%to_s_encoding", x)` |
| `io.external_encoding`（中身が UTF-8 と言い切れる） | `io.is_a?(StringIO) ? nil.%conv("%string_encoding", "UTF-8", "") : io.external_encoding` |
| `Encoding::UTF_8` | `nil.%conv("%encoding", "UTF-8")` |

- 添えた答えは、実行時の中身が ASCII だけのときに使う。ASCII でない文字を含めば UTF-8、バイト列の String なら持っている encoding
- US-ASCII は、CRuby モードでは US-ASCII、Spinel モードでは UTF-8 と答える
- 言い切れない `x.encoding` は、今までどおりふつうの呼び出しに読む。ASCII だけの中身なら意味論の対象外で、違う答えは返さない

### たどり方

引数・インスタンス変数・定数・メソッドの値・ブロックに渡す値には、名前ごとに、プログラムのどこかから入る String の種類を全部合わせて持つ。
種類が増えなくなるまで全体を読み直す。どの名前に入るか追えない所（Struct のメンバー・Proc の引数・`next v` など）には UTF-8 の String しか入らないと
仮定し、そうでない値が入りうる所が1つでもあれば仮定を捨てて、リテラルとローカル変数だけから言えるものを答える。

名前を書かなくても組み込みのメソッドが呼ぶもの（自分で定義した `each`・`to_ary`・`to_str`・`call` など）が渡す値も、追えない所に含める。
数字だけの String の範囲（`"08".upto("11")`）が作る String は US-ASCII、`Integer#chr` は 128 以上なら ASCII-8BIT なので、どちらも UTF-8 とは言わない。

組み込みのメソッドは、UTF-8 の受け手と引数から UTF-8 の String だけを作るものを表（`KEEPS`）に持つ。表にない名前の呼び出しは、
何が起きるか分からないものとして扱う。

### ほかの案

- **String の値に印を持たせる**（`Value.str` に encoding を足す）。いちばん素直で、引数や配列を通っても正確に追える。ただし `.str` は
  既存の補題と仕様のほぼすべてに出てくるので、主張を大量に変えることになる。いまの利益（`encoding` の答え）に見合わないので見送った
- **US-ASCII の String をバイト列の String（`HeapObj.byteStr`）にする。** `to_s` の結果の値が変わるので、同じ理由で見送った。バイト列の String は
  使えるメソッドも少ない

## 意味論の対象外のまま残るもの

- 同じ名前に UTF-8 と US-ASCII の両方が入りうるもの（`f("a")` と `f(1.to_s)` の両方がある `f` の引数の `encoding` など）
- `join`・`inspect`・`name`・`chr`・例外の `message` の結果（中身やロケールで変わる。`join`・`inspect`・`chr` の一部は 2026-12-24-byte-literals.md で入れた）、`pack`・`unpack` の結果、`$1` など
- Symbol を使うプログラムで、種類の分からない `x[i]`（Symbol の `[]` は US-ASCII を返す）
- 引数なしの `StringIO.new`（encoding がロケールで変わる）
- `x&.encoding`

## 確かめ方

`make check` の `string-encoding-check`:

- `--table`: 解析が持つメソッドの表を、CRuby で受け手と引数を総当たりして確かめる
- `--analysis`: ランダムなプログラム 2000 本と、抜け道を手で書いた例（tests/string_encoding/cases.rb）で、解析の答えが CRuby の実行結果と同じかを確かめる
- 引数なし: ランダムなプログラムで、CRuby・Spinel と意味論を比べる

このほかに、書いたときの確かめとして、Spinel のテスト（test/*.rb）と tests/programs・tests/spinelean_survey の変数の読み出しすべてに
検査を差し込んで CRuby で動かし、解析の答えと実際の encoding を比べた。見つかった抜け道は tests/string_encoding/cases.rb に足した。
