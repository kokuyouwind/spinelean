# Proc の call に渡すブロックと Hash#to_proc（2026-12-14）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/decisions/2026-12-13-proc-compose-curry.md で残した Proc の項目と、計測の直しで数えられるようになった `Hash#to_proc` を足す。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## Proc の `call`（と別名）に渡すブロック

`f.call(1) { |v| ... }`・`f[1] { }`・`f.===(1) { }`・`f.yield(1) { }` のブロックは使われない。CRuby では Proc の引数に `&b` があるときだけ
ブロックを受け取り、本体の `yield` は Proc を作ったメソッドのブロックを指す。harness/ast.rb は Proc の引数に `&b` を読まないので、
意味論ではいつもブロックなしの呼び出しと同じにした（`blockDispatchO` の Proc の場合。ブロックは評価もしない）。
Spinel も同じ値を出す。

harness/ast.rb は `call`・`[]`・`===`・`yield` を、引数つきでもブロックつきで読む名前（`PROC_CALL_SENDS`）にした。
レシーバが Proc でないとき（たとえば `[1, 2].[](0) { }`）は、これまでどおり組み込みのメソッドの場合分けに進む（多くは意味論の対象外）。

## `Hash#to_proc`

CRuby 4.0.4 の hash.c の `rb_hash_to_proc` は、引数1つの lambda（C の関数の Proc）を作り、呼ぶと `rb_hash_aref`（`h[k]`）を返す。
意味論では、ふつうの Proc（`HeapObj.proc`）で `lambda { |%k| %h[%k] }` を作る（`hashProcObj`。`%h` に Hash を入れた環境）。
新しいヒープの種類は足さない。そのため、

- 呼ぶと `h[k]`（既定値も、呼んだときの Hash の中身も使う）。引数の数が1でなければ ArgumentError（lambda の検査）
- `lambda?` は true、`arity` は 1、`curry` は1引数の curry、`curry(n)` は n が 1 でなければ ArgumentError
- `<<`・`>>` の合成、`to_proc`、`==`（同じ番地だけ等しい。CRuby も `h.to_proc == h.to_proc` は false）

がそのまま決まる。`parameters` は CRuby では `[[:req]]`（名前なし）なので、`%` で始まる引数の名前は出さないようにした（`procParamRow`）。

## 入れないもの

- `call` を持つオブジェクトとの合成（`f << obj`）: 固定版の Spinel はコンパイルを断る（`unsupported call: ... CallNode <<`）。
  Spinel で書けないので対象外のまま（意味論の対象外）
- ブロックに `&h` で Hash を渡す形（`xs.map(&h)`）: harness/ast.rb が `&` で読むのは Proc の変数と Symbol だけ。今回は入れない

## Spinel との差

固定版の Spinel は `{ 1 => 2 }.to_proc.parameters` を `[]` にする（CRuby は `[[:req]]`）。下書きは非公開の Artifact
「Spinel バグ報告の下書き」の reports/2026-12-14-hash-to-proc-parameters.md。
