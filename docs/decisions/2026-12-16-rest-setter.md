# 可変長引数 `*r`・呼び出しの `*xs`・代入のメソッド `def x=(v)` と Observable の実証（2026-12-16）

docs/decisions/2026-12-16-object-introspect.md の続き。Spinel の `packages/observer/observer.rb`（ruby/observer 0.1.2）を書き換えずに
読むのに残っていた2つ（可変長引数と代入のメソッドの定義）を入れ、Observable を写して通知の性質を証明した。

## 意味論（Syntax.lean・Eval.lean）

- **可変長引数**: `MethodDef.rest : Option String`（既定は none）。`invokeDefO` は `rest = some r` のメソッドを、`r` を最後の引数にして
  既定値を空の配列 `[]` にしたメソッド（`MethodDef.restDef`）として呼ぶ。`params` に入りきらない引数があれば、その並びを新しい配列
  （ヒープの末尾）にまとめて `r` に入れる。入りきる数なら既定引数の仕組みがそのまま `r = []` を入れる（呼ぶたびに新しい配列。
  CRuby と同じ）。足りないときの ArgumentError のメッセージは `expected 1+` の形（`restArityTag`）。
  `rest = none` のときの `invokeDefO` は前とまったく同じ式（`match m.rest with | none => もとの式`）なので、読めていたプログラムの
  意味は変わらない
- 可変長引数のメソッドにブロックや `&p` を渡す呼び出し（`invokeBlockO`・`invokeProcArgO`）は、まだ意味論の対象外（`restBlockOom`）
- **呼び出しの `*xs`**: `objIntrospect` の `%splat`。`harness/ast.rb` が `o.f(a, *xs)` を `o.%splat(:f, a, xs)`、`o.__send__(m, *xs)`・
  `o.send(m, *xs)` を `o.%splat(m, xs)` に読む。最後の引数が配列ならその要素を、nil なら何も並べずに、メソッド表の `C#f` を呼ぶ
  （`__send__` と同じ道。受け手は Struct・Data でないユーザーのクラスのオブジェクト）。配列でも nil でもない `*x` は対象外
- **代入のメソッド**: クラスのメンバーの名前に `x=`（`isSetterName`）を許した。メソッドとしてはふつうのメソッド `C#x=`

## 読み取り（harness/ast.rb）

- `def f(a, b = 1, *r)` を読む（名前のない `*`・`*r` の後ろの必須の引数は読まない）。引数なしの `super` は、可変長引数の
  メソッドの中では読まない
- 呼び出しの `*xs` は、最後の引数1つだけ。ファイルのクラスのメソッド（組み込みと Object のメソッドの名前でないもの）の呼び出し、
  クラスの中でレシーバなしに書いたその呼び出し（`self.f(*xs)`）、`__send__`・`send` だけを読む。トップレベルのメソッドと組み込みの
  メソッドの `*xs` は読まない
- **`o.x = e` の値**: Ruby では代入の式の値は e で、メソッド `x=` の値ではない。クラスに def で書いた代入のメソッドの名前なら、
  `%asgnNr = o; %asgnNv = e; %asgnNr.x=(%asgnNv); %asgnNv` と読む（o と e を1回ずつこの順に評価する）。o が self かローカル変数で、
  e が値の決まったリテラル（Integer・Float・Symbol・nil・true・false）なら隠れた変数を使わず `o.x=(e); e`。`attr_writer` の名前は
  今までどおり（そのメソッドの値が e）。def で書いた代入のメソッドへの `o.x += e` などは読まない

## Observable の実証

`tests/programs/observable.rb` に `Observable` のメソッドの本体を書き換えずに写した（長いコメントと VERSION だけ省いた）。
観測する側は Spinel のテスト（`test/observer_notify.rb`・`observer_changed.rb`）の Watcher・Log と同じ働きのクラスを、
オブジェクトの同一性を持つ形（`initialize` の外でインスタンス変数に代入するのでヒープに置く）で書いた。値オブジェクトは
Hash のキーにできない（docs/decisions/2026-12-16-object-introspect.md）。

仕様は `lean/SpinelSem/Specs/Observable.lean`。観測する側の呼び出しを、Hash `@observer_peers` の組の順に1回ずつ
メソッドを呼ぶ関係 `Notified` で書いた（呼ばれる側のふるまいは前提にして、どのクラスの観測する側にも使える形）。

- `notify_unchanged`: changed でなければ、誰にも通知せず nil を返す（状態は引数の配列がヒープに増えるだけ）
- `notify_changed`: changed なら、組の順に `o.f(*xs)` を1回ずつ呼び、`@observer_state` を false に戻して false を返す
- `add_observer_new`: 新しい観測する側を登録すると、組の末尾に足す。Hash は組を入れた順に回るので、通知は登録した順になる

呼ばれる側は Hash と引数の配列を書き換えないことを前提にした（`Notified` の各段）。観測する側が通知の中で
`delete_observer` などを呼ぶ形は、CRuby では繰り返し中の Hash の書き換えで、扱わない。

## Spinel

`tests/programs/rest_setter.rb`・`observable.rb` は CRuby と Spinel（固定版）の出力が一致する。
