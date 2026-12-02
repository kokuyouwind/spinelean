# 段階51: Enumerator の外部イテレータ（next・peek・rewind）と Kernel#loop（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階50 の「次の候補」のうち、
Enumerator の `next` を本命にし、`next` を使うのに要る `loop`（StopIteration で止まる）を合わせて入れた。CRuby と Spinel（固定したタグ）で
`next`・`peek`・`rewind`・`loop` が動き、出力が一致することを先に確かめた。

## 入れたもの

- **`next`・`peek`・`rewind`**（`Eval.lean` の「外部イテレータ（段階51）」。`enumrOwnMethods`）: 段階50 の Enumerator（ヒープのオブジェクト）の
  メソッド。インスタンス変数 `@%pos`（次に返す位置）・`@%peek`・`@%has_peek`（`peek` で覚えた値）・`@%done`（最後まで回った印）を足した
  - `next`: `%each_pack` を最初から回し直し、`@%pos` 番目に渡された値で `break` して返し、位置を1つ進める。値が2つのもの
    （`each_with_index`・`with_index`・`each_with_object`）は配列1つにまとめた値（CRuby も `[x, i]` を返す）
  - `peek`: `next` と同じ値を返すが位置を進めない。値を覚え、続く `next` は同じオブジェクトを返す（CRuby の `e->lookahead`）
  - 最後まで回ると StopIteration（"iteration reached an end"）。`@%done` を立て、`rewind` まで StopIteration のまま
  - `rewind`: 位置・覚えた値・終わった印を消して self を返す
- **`loop { ... }`**（`loopM`）: `harness/ast.rb` がレシーバなしのブロックつきの `loop` を、内部のトップレベルのメソッド `%loop`（値を使わない位置）・
  `%loop_v`（値を使う位置）のブロックつきの呼び出しに読む。本体は `begin; while true; yield; end; rescue StopIteration; ...; end`。
  ブロックなので、ブロックの中で初めて代入した変数は回るたびに新しくなる（`while` への読み替えにしなかった理由）。`break v` の値は v、`next` は次の回
- 定理の対象: `tests/programs/enumerator_next.rb`（`Specs/EnumeratorNext.lean`。全体の出力の定理）

## 決めたこと

- **回し直しで Fiber の代わりにする**: CRuby の `next` は Fiber の中で `each` を回し、値を渡すたびに止める。意味論は Fiber を持たないので回し直す。
  同じ値になるのは、回す本体が組み込みのメソッドだけで副作用がないことと、配列の `each`・`map`・`select`・`reject`・`each_with_index` など
  （array.c の `rb_ary_each` などは `i < RARRAY_LEN(ary)` を毎回読み、`RARRAY_AREF(ary, i)` を渡す）は「i 番目に渡すのは、そのときの配列の i 番目」なので、
  `next` のあいだに配列を書き換えても Fiber と同じになること。Range・Integer・String（値）は書き換えられない
- **終わった印**: CRuby の Fiber は最後まで回ると終わり、そのあと配列が伸びても値を渡さない。回し直しはそのままでは伸びた要素を返すので `@%done` で止める
- **意味論の対象外にしたもの**:
  - Hash の Enumerator の `next`（Fiber が Hash を回しているあいだにキーを足すと CRuby は RuntimeError。回し直しはこれを起こさない）
  - 配列の `each_slice`・`each_cons` の Enumerator の `next`（Fiber の中の組み立てかけの塊が、そのときの配列と食い違いうる。Range は対象）。
    `with_index` などで重ねた Enumerator は、元の Enumerator について同じ判定をする（`%next_ok`）
  - 値を使う位置の `loop` が StopIteration で終わる形（CRuby の値は StopIteration#result。意味論の例外はクラスとメッセージだけで値を持たない）。
    `break v` で終わる形と、値を使わない位置の `loop` は対象
- `e.result`・`size`・`next_values`・`feed`・ブロックなしの `loop`・`Enumerator.new { |y| ... }` はまだない（`harness/ast.rb` が読まないか、意味論の対象外）
- `Integer#next`・`String#next`（`succ`）は今までどおり意味論の対象外（`harness/ast.rb` は `next` をレシーバつきで読むようにしたが、Enumerator 以外の `next` は
  「Object のメソッド」として意味論の対象外になる）

## Spinel との差（reports/ に下書き。提出はしていない。束 T19）

- `reports/2026-12-03-enumerator-next-live-array.md`: Array#each の Enumerator の `next` が、作ったときの配列の要素を返す
  （`tests/programs/spinel_bug_enumerator_next_live_array.rb`）
- `reports/2026-12-03-stop-iteration-result-map.md`: map の Enumerator の StopIteration#result が要素の配列になる（意味論は対象外の形なのでテストなし）

## 次の候補

`next` の一般の仕様（組み込みの配列の `each` の Enumerator について「`next` は `ys[k]` を返して位置を進める」。`each_arr_stops` と、Enumerator の
メソッドの呼び出しを2段たどる補題が要る）、`loop` の一般の仕様（StopIteration で止まる不変条件の形）、ブロックを覚える Enumerator
（`chunk { }.each { }`）、組み込みの Array の `find`・`any?` の一般の仕様、Float の比較の推移律、StopIteration#result。
