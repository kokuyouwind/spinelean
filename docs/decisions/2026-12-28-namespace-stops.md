# 入れ子のクラスとモジュールの書き換えが、ファイル全体をやめる形を減らす（2026-12-28）

`NamespacePass` は、たどれない定数が1つでもあるとファイル全体の書き換えをやめる。入れ子のあるモジュールで読めない Spinel のテスト 533 本のうち
378 本がここで止まっていた。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 見積もり

378 本の停止を全部無視して読むと、一致まで届くのは 14 本だけで、残りは別の理由でも止まる。別の理由が1つだけのものが約 34 本あるので、
見込みは約 40 本とした。1つの原因で多くの本数を止めているものはなく、多い順に直した。

ファイル全体でやめる代わりに、関係のある定数だけを断る形も調べた。出したものと出さないものが混ざると、同じ名前の定数の行き先が
文面からは決まらない。そこで「どこにもないと言い切れる定数」だけを、読んだところで NameError にする形にした。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| `Err = ArgumentError`、`Alias = M::C` | 別名の先のクラスとして読む |
| `class Short < self`、`class Foo < Foo`、`class C < (B)` | 書いた位置で見えるクラスを上のクラスにする |
| 後で定義する定数、どこにもない定数 | 1度だけ上から動く場所では、位置で決める。どこにもなければ、そこで NameError にする（`NamespaceMissing`） |
| `defined?(M::C)` | 答えが1つに決まるときだけ、その文字列か `nil` にする |
| トップレベルの `include M`、`Object::X`、`IO::RDONLY` | 定数の行き先をたどる。数の定数は値にする |
| `inherited`・`included` などのフックがある | フックに渡るクラスの名前を、文字列にするところで元の名前に戻す。前はファイル全体をやめていた |
| `ancestors`、`method`・`instance_method`、`warn`、ブロックを渡す `instance_eval`・`instance_exec`・`class_exec` | 同じく、クラスが入りうる値として読む。文面を渡す `class_eval("…")` は読まない |
| 中のクラスを出した後に空で残る `module M; end` | 後ろのものは消す。はじめのものも、次に開くまで誰も `M` を読まなければ消す（`ReopenPass`） |
| 本体に直接書いた `rescue K => e` | `rescue K; $v = $!` にする（`BodyLocalPass`） |
| `App::OpenStruct` のような、ライブラリと同じ名前の中のクラス | 外に出した後で、`LibraryPass`・`SyncPass` をもう一度使う（`NestedLibraryPass`・`NestedSyncPass`）。前の段が断った語は、書き換えの後では隠れていることがあるので、名前の重なりがあるファイルに限る |

## 見つけて直した、前からの誤り

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| `class Base; def self.f = "#{self}"; end` を継承した入れ子のクラスで `App::Kid.f` | `App__sr_Kid` と表示した。`extend` したモジュール、`class << self`、`class Object` の中の `self` も同じ | `App::Kid` |
| モジュールの関数が読む `X` を、関数を呼んだ後に同じ本体で代入し、外側にも `X` がある | NameError になった（Ruby は外側の `X` を読む） | 読まない |
| クラスの本体の `zz` を、後ろに書いた `def self.zz` より前に動かす | NoMethodError になった | NameError |
| `class E < E`（上の `E` が別のモジュールの中にだけある） | 読む側が止まらなくなった | 読まない |
| 同じ名前のクラスの後に定数を代入し直した `M::C` で、`defined?(M::C::K)` | `"constant"` になった | 読まない |

## 効果

Spinel のテストと `tests/programs` を main と読み比べた（読み方の変わった 128 本を CRuby の結果と比べた）。

| main → この変更 | 本数 |
| --- | --- |
| 読めない → 一致 | 44（うち 1 本は、この変更で足した `export_formats.rb`） |
| 読めない → 対象外 | 7 |
| 対象外 → 読めない | 3（`require "tmpdir"` と `Dir` の列挙。前も一致していなかった） |
| 一致 → それ以外、違う値 | 0 |

## 残り

1〜3 本ずつに分かれたので、ここで区切る。

- 条件・メソッドの中の `class`・`module`（約 20 本。形がばらばら）
- `const_set`・`constants`・`private_constant`・`const_missing` のあるファイル
- `IO::Buffer` などを開くか、値の種類がわからないものを文字列にするところがあるファイル（約 10 本）
- 動く文が両方にある、2つに分けたモジュール（`module M defined twice`）
- `io_buffer_method_defined_private`・`builtin_reopen_beside_nested_class_of_its_name` は、止めるのをやめると違う値になるので、止めたままにする

## 検査

- `harness/namespace_check.rb`（`make check` の `namespace-check`）: 別名・`< self`・`class C < C`・ない定数の文面・`defined?`・フック・`ancestors`・
  本体の `rescue`・分けたモジュールを重ねたランダムなプログラム（`ShownProgram`）を足した。書き換えの前後を CRuby で動かして比べる。
  `class In < self` を親より先に置いてしまう誤りは、この検査が見つけた（この変更の途中のもの）
- Spinel のテスト全部を、main とこの変更で読み比べ、読み方の変わったものだけを CRuby の結果と比べた
