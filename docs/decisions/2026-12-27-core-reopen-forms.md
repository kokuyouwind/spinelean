# 組み込みのクラスの開き直しをさらに読む（2026-12-27）

Spinel のテストのうち 146 本は、組み込みのクラスかモジュールを開き直す形だけが理由で、ファイル全体が読めなかった。形ごとに分け、
読む前の書き換えで読めるものを足す。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| `class Array; def self.new(*a) = …; end`・`self.[]`・`self.allocate`・`self.open` | トップレベルの関数。クラスを値として受け取った変数からの呼び出しは、そのクラスかを見て呼び分ける | `CoreMakerPass`・`CoreSingletonPass` |
| `class Integer; LIMIT = 3; end` | トップレベルの定数 `Integer__sr_k_LIMIT` | `CoreConstantPass` |
| `class ArgumentError; def initialize(m = nil) = super("A:#{m}"); end` | 文面を計算する関数。組み込みの操作が投げた例外は、捕まえたところで文面を計算し直す | `ErrorInitPass` |
| 例外クラスの `message`・`to_s` の置き換え | 文面に書いた呼び出しからだけ呼ぶ関数 | `CorePass` |
| `class Array; def inspect = …; end` と `p x`・`puts [x]`・`"#{x}"` | 中で呼ぶ `inspect` を文面に書き出した関数 | `CorePass`（`ImplicitCalls`） |
| `Float(x)`・`Rational(x)`・`Complex(x)` と、Array・Hash・Range に足した `to_f` など | 足した定義を呼ぶ関数 | 同上 |
| `xs.include?(x)`・`xs.index(x)` と、置き換えた `==` | 要素ごとに置き換えた `==` を呼ぶ関数 | 同上 |
| `class Class`・`class Module` に足したメソッド | クラスの値とモジュールの値で呼び分ける関数 | `CorePass` |
| 同じ名前の定義し直し、定義の前後にある呼び出し | どの版まで定義したかを覚えて選ぶ | `CorePass` |
| 開いたクラスの `private` のメソッド | 外から呼べば NoMethodError を投げる関数 | `CorePass` |
| Array・Hash・String の `@x` | `dup` と、Hash の `merge`・`compact` で写す | `CorePass` |
| このファイルのクラスにも include するモジュールを `class String; include M; end` | メソッドを本体に写す | `CoreMixinPass` |
| `x.public_send(:f, 1)`（f は開いたクラスに足したメソッド） | `x.f(1)` | `LiteralSendPass` |

`tests/programs/volume_ceiling.rb` は、`Integer` に足した上限と関数で数を収めるプログラムで、どんな整数を渡しても 100 を超えないことを
`Specs/VolumeCeiling.lean` の `volume_call` で証明した。

## 例外の文面の計算し直し

組み込みの例外クラスの initialize は、受け取った文面を覚えるだけなので、先に計算した文面を渡しても同じ例外になる。`raise K, "x"` は
`K.new(関数("x"))` にする。組み込みの操作（`Integer("z")` など）が投げる例外でも、CRuby は文面1つで initialize を呼ぶので、`rescue` の入口で
計算し直す。自分で投げた例外は計算ずみなので、`$__sr_own` で見分ける。

- KeyError・NameError・NoMethodError は、組み込みの操作が initialize を呼ばずに作る。計算し直さない
- FrozenError は、`can't modify frozen String: ` までで initialize を呼び、値の `inspect` を後から同じ文字列に足す。受け取った文字列をそのまま渡す
  initialize では足した分も見え、新しい文字列を作る initialize では見えない。どちらか言い切れなければ対象外で止める
- 捕まえられずに終わる例外の文面は、プログラムの終わりに Ruby が読む。文面から「全部捕まえる」と言えるファイルだけを読む（`CoreFacts#all_caught?`）

## 途中で見つけて直した誤り

前からある書き換えの誤りも、足したランダムな差分テストで見つけて直した。どれも、書き換えた文面が CRuby で違う結果になる形。

- `[[], [obj, 1]].join("-")`: 入れ子の配列の中のオブジェクトの `to_s` を呼んでいなかった
- `String(obj)`: 自作の `to_s` を呼ばず、対象外で止まっていた
- `class RangeError; def initialize(m = nil) = super(); end` と `class StandardError; def initialize …` があるとき、`super()` を消していた
- `class Object; def f = self.class; end` をモジュールの値に呼ぶと、Module でなく Class になっていた

全プログラムの比較（`make changed-programs`）で、新しい段の誤りも 12 件見つけて直した。`send(:format)` のように組み込みの private な名前、
`Kernel.respond_to?(:f)` のように関数があるかを聞く形、例外を継承したクラスの super、捕まえない例外の文面など。

## 効果

`make changed-programs` で main と比べて、足したテスト10本を除き、読めない→一致 57 本、対象外→一致 3 本、読めない→対象外 4 本。違う値になったもの、一致しなくなったものはない。
この題材だけが理由で読めなかった 146 本のうち 47 本が一致した。

## まだ読めない形

`Eval.lean` を変えないと読めないもの: Rational の `equal?`、`nil`・整数などの `@x`、`Object#to_s` の番地、引数の数の違う `String#<<`（1〜2 本ずつ）。

読む側で残るもの: `method_missing`・`undef`・`instance_eval`・`prepend` を使う形（約17本）、`Range#each` とブロックなしの `map`（約7本）、
MatchData の `==`・`===`（4本）、`*[]`・`**nil` を渡す形、initialize ごと置き換えた Set、super だけの `respond_to?`、Hash・Object への `include Comparable`。

## 確かめ方

- `harness/core_reopen_check.rb` の `errors`・`shown`・`additions`（`make check` の `core-reopen-check`）: 上の形を混ぜたランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/core_error_inits.rb`・`core_class_values.rb`・`core_ivar_copies.rb`・`core_inspect.rb`・`core_literal_sends.rb`・`core_reopen_forms.rb`・`core_reopen_mixins.rb`・`volume_ceiling.rb`
- `tests/programs/spinel_bug_reopened_scalar_inspect.rb`・`spinel_bug_hash_merge_block_ivar.rb`: Spinel が CRuby と違う形
