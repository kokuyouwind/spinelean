# 本当にない名前の呼び出しを NoMethodError にし、`respond_to?` の範囲を広げる（2026-12-25）

[2026-12-24-out-of-model.md](2026-12-24-out-of-model.md) の続き。前は Integer・Array など、メソッドの一覧の表があるクラスの値だけで決めていた。
ファイルのクラスのオブジェクト・Struct・クラスの値・Enumerator・Regexp・例外などに広げる。

## 1. 「ない」と言い切る条件

メソッド表に `C#m` がないとき、CRuby でも `C` の値が `m` を持たないと言い切れるときだけ、NoMethodError にする（`absentErr?`）。
言い切るには、次のすべてが要る。

- `C` の祖先が、どれもファイルのクラスか、組み込みのメソッドの一覧の表があるクラス・モジュール（`corePublicOf`）
- `m` が、その表にも、Object・Kernel の public・private のメソッドにもない
- `m` が、標準ライブラリが足しうる名前（`coreLibraryNames`）でも、書き換えが別の名前にしたメソッドの元の名前でもない
- `m` が、Ruby が値に暗黙に問い合わせる名前（`to_str`・`each`・`coerce` など。`topReservedNames`）でない。
  組み込みのメソッドが変換の途中で尋ねたときは、NoMethodError とは別の例外になるため

CRuby にはあって意味論が知らないだけの名前は、これまでどおり意味論の対象外で止まる。`harness/library_sources/` の定義を使う分だけ
ファイルに入れる `StringScanner` などのクラス（`partialLibraryClasses`）と、書き換えが作ったクラスも、対象外のまま。

表は `harness/tables_check.rb --update` が固定した CRuby から作り、`make check` の `tables-check` が照合する。手では書かない。

## 2. 足したもの

| 形 | いま |
| --- | --- |
| `o.zork`・`o.__send__(:zork)`（ファイルのクラス・Struct・Data・Set・Enumerator・Regexp・例外など） | `undefined method 'zork' for an instance of C` |
| `k.zork`（`k` はクラスの値） | `undefined method 'zork' for class K` |
| `o.zork`（`zork` はトップレベルの `def` だけにある） | `private method 'zork' called for an instance of C` |
| `respond_to?`: クラスの値・Struct・Data・Enumerator・Regexp・Proc・例外・Comparable や Enumerable のクラスのオブジェクト・小数や文字列の Range | 表とファイルの定義で決める |
| `5 =~ /x/`・`5.match(/x/)` | NoMethodError。`/x/.match(5)` は TypeError |
| `o === x`・`o <=> x`（`C` が定義していないとき） | 同じオブジェクトか `==` で等しければ true・0、ほかは false・nil |
| `o.send(:send, :m)`・`o.send(:class)`・`s.send(:m)`（`s` は Struct・Data） | 中の名前のメソッドを呼ぶ |

オブジェクトが同じかどうかを意味論の値から決められないとき（中身の等しい、書き換えないオブジェクト）は、`===`・`<=>` は対象外のまま。
特異メソッドを持つオブジェクトの文は `#<Object:0x...>` で番地が入るので、対象外のまま。

## 3. 確かめ方

- `harness/missing_method_check.rb`（`make check` の `missing-method-check`）: いろいろな値に、CRuby の組み込みのクラスのどれかが持つ名前と
  作った名前を、呼ぶか `respond_to?` で尋ねるプログラムを乱数で作り、CRuby・Spinel・意味論を比べる
- `tests/programs/missing_calls.rb`・`optional_price.rb`
- 前は対象外で止まっていた Spinel のテスト 2,263 本: 一致が 90 本増え、違う結果になったものはない

検査で、前からの誤りを2つ見つけて直した。

- Integer・Float・String の値に、トップレベルの `def` と同じ名前を呼ぶと、`undefined method` の文になっていた。正しくは `private method`
- クラスの値に `key` などを呼ぶ書き換えの文が、`for an instance of Class` になっていた。正しくは `for class K`

## 4. 残り

- nil・true・false・Symbol・Array・Hash・Range・Proc・例外の値に、トップレベルの `def` と同じ名前を呼んだときの文は、`undefined method` のまま
  （正しくは `private method`）。例外のクラスは合っている。この値の呼び出しはメソッド表を受け取らない `evalSend` が決めるので、
  直すには `evalSend` を開く証明の多くに手を入れることになる
- `5.send(:upto, 7)` のように、組み込みの値に、組み込みのメソッドを名前で呼ぶ形
- `o.method(:m)`・`o.methods`・`o.send(:instance_variable_set, ...)`
