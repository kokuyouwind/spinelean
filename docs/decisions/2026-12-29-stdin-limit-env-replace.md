# 2026-12-29 main の全体チェックで見つけた、読み方の誤りの直し

main の全体チェックで、種を変えた検査（種 122904）が見つけた誤りの直し。どれも前からあったもので、意味論（Eval.lean）は変えない。

## 入力の終わりの gets(n)

`$stdin.gets(n)` は、n バイト目が文字の途中なら、その文字の終わりまで読む。それで入力の残りをちょうど読み切ると、空の文字列が
次の行として残った。`"é"` を `gets(1)` で読んだ後の `eof?` が false に、次の `gets` が nil でなく `""` になった。
読み切ったときは何も戻さないようにした。

## ENV.replace の例外

`ENV.replace({ "x\0" => 1 })` は、CRuby では名前の `\0` の ArgumentError になる。`ENV[]=` と `update` は、同じ組でも値の型の
TypeError が先になる。書き換えで使うクラス（`harness/library_sources/env.rb`）は `replace` でも `[]=` と同じ順で調べていた。
`replace` だけ、組ごとに名前を先に調べる。

`input-check` と `env-check` の決まったプログラムに足した。

## 引数のない lambda の given

`f = ->() { … }` を `f.(*nil, 7, z: 1)` と呼ぶと、CRuby 4.0.4 の ArgumentError はキーワードを数えずに「given 1」と書く。
`*x` とキーワードの両方がある lambda の呼び出しは、この数が決まらないので読まないか、数が合わなければ対象外で止める決まりだった。
呼ばれるところを全部は追えない Proc（ほかのメソッドに渡したものなど）のキーワードを Hash に書き換える道だけ、この決まりから漏れて
「given 2」になっていた。`->` か `lambda` のあるファイルでは、その道も書き換えない。`proc-check` の決まったプログラムに足した。

## include と extend の両方をしたモジュールの super

モジュール M の `foo` の `super` は、M を include したクラスではオブジェクトのメソッドを、extend したクラスではクラスの関数を呼ぶ。
書き換えは、オブジェクトのメソッドの `super` と、クラスの関数の `super` を別々に行うので、両方がある名前では、後の書き換えが、
先に足した呼び出し先（`__sr_after_M_foo`）を消し、NoMethodError になった。その名前を持つモジュールを extend したクラスがあれば、
2つをまとめて書き換える。

## 開き直した下のクラスが、上のクラスの private なメソッドを定義し直す形

`class A; private def g = 1; end; class B < A; end` の後、`class B; def g = 2; end` と開き直すより前の `B.new.g` は、CRuby では
private の NoMethodError になる。可視性の書き換えは「B は g を公開で持つ」とだけ見て、A の `g` を呼んでいた。
2つの本体の間に何かを動かす文があれば、いまの可視性を変数で持つ書き方（2026-12-28-class-body-forms）にする。

## printf を持たないものへの printf

`o.printf(…)` は `print` に書き換えて動かすので、`o` が IO でも StringIO でもないときの例外の文が「private method 'print' called」に
なっていた。`print` ではなく `printf` を呼んで断らせる。

どれも `super-check`・`visibility-check`・`stream-check` の決まったプログラムに足した。次の3つは `rewrite-mix-check` の見つけた形の一覧に足した。

## 別のクラスが持つ名前の、かっこも引数もない呼び出し

`class Foo; def corner = bump; end` の `bump` が、後で開き直して足すメソッドなら、それより前の呼び出しは NameError になる。読む側は、
前に同じ名前の def があれば「もうある」とみなし、NoMethodError になる `self.bump` と読んでいた。上のクラスでも開き直しでもない、別の
トップレベルのクラスの def は数えない。

## 入れ子のクラスの name を、ほかの呼び出しを通して equal? に渡す形

`m.name.equal?(f(A::B.name))` は、直接渡す形（2026-12-28-object-methods）と違い、内側の `name` だけ名前を戻すので新しい String に
なり、false になった。`equal?` や `frozen?` の受け手か引数の中にほかの呼び出しを挟んだ `name` があれば、読まない。

## Hash の to_h などに渡す `{ |k, *r| … }`

受け手が分からないとき、`*r` のあるブロックは1つの引数で受ける形に書き換える。Hash の `to_h`・`select`・`reject` などはキーと値の2つを
渡すので、`r` がいつも空になった。これらのメソッドで受け手が Hash なら、対象外で止める。

## 終わらない Spinel のプログラムを待つ時間

`socket-check` の種 122904 の1本で、Spinel は `recv(0)` の後の `MSG_PEEK` がデータを消費し、次の `read` が届かないデータを待ち続けた。
ランダムな差分テストの共通の手続き（`harness/random_compare.rb`）は、CRuby と意味論にだけ時間の上限を付けていたので、検査も終わらなかった。
Spinel の実行にも同じ上限を付ける。時間切れは、ほかの Spinel だけの違いと同じく、CRuby と意味論の一致だけを見る。

## Object の組み込みのメソッドを private にするファイル

`source-rewrite-check` の全部で、Spinel の test/root_private_word_hook.rb（`class Object; private :methods, :frozen?; end`）が、書き換えた
後だけ終わらない再帰になった。例外の `args` を求めるために足す関数も断られて `method_missing` に行くため。前から同じ文面だったが、
比べるときのスタックの大きさが変わるまでは「比べられない」に数えていた。意味論はこのファイルをもともと読まないので、値の誤りではない。
Object・Kernel・BasicObject の中で名前を渡して private にするファイルでは、例外の `args` などを書き換えない。
