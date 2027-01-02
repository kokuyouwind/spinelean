# クラスの表の読み方で、外から来る値と組み込みのクラスの作り方に答える（2027-01-02）

クラスの表を使う読み方（[2027-01-01-class-world-reader.md](2027-01-01-class-world-reader.md)）で、
[2027-01-02-world-error-parts.md](2027-01-02-world-error-parts.md) の後も途中で対象外に止まっていた Spinel のテスト 2,319 本から、次の題材を選んだ。
最後まで動いて CRuby と同じになるテストが 87 本増えた。違う値は 0。

## 外から来る値

`ENV` と、`RUBY_ENGINE` などの定数。使い方は `harness/world_outside.rb` が見て、2つに分ける。

- 名前を文字列で書いた `ENV["X"]`・`ENV.fetch("X", v)` などと、`RUBY_ENGINE == "ruby"` だけのファイルは、その場で値を読む式にする
- ほかの使い方があるファイルは、ENV のオブジェクトや定数を作る定義を先頭に足す。ENV のメソッドは、いまの読み方と同じ
  `harness/library_sources/env.rb` を使い、例外の中身の違うものだけを `harness/world_prelude/env.rb` に書く

値は、いまの読み方と同じ `SpinelAst.with_input` が入れる。次のものと一緒に使うファイルは読まない。

- エンコーディングを見るもの。外から来る String のエンコーディングはロケールで変わる
- 同一性を見るもの。ENV の値は読むたびに新しい String になる
- `Time`。書き換えた `TZ` が時差に効く

## 組み込みのクラスの作り方

- Hash の既定値のブロックと `default_proc=`。ブロックは印をつけて既定値の場所に持つ。`dig`・`values_at`・`format`・`gsub` など、ブロックを
  呼びうる組み込みのメソッドのうち、まだ呼べないものは止める
- Hash・String・Array の `initialize`（`capacity:`、引数の数と型の例外、`Array.new(2, 3) { … }`）。大きすぎる長さは、配列を作る前に例外にする
- `Time.at`・`Time.utc`・`Time.gm` に整数を渡す形、`Regexp.new`、`BasicObject.new`、小数や有理数を渡す `Rational`・`Complex`、
  `Integer`・`Float` の `exception:`
- BasicObject の値が要素にある配列などを組み込みのメソッドに渡すと、`==` などを呼べずに例外になりうるので、決めたメソッドのほかは止める

## 例外のクラス

意味論の例外の表にない NotImplementedError・LoadError・ScriptError・RegexpError などは、中身のないクラスとして先頭で作る。終わりかたの違う
SystemExit と SignalException は入れない。

## 止めるようにしたもの

- 組み込みのメソッドを Method の値にした後で、同じ名前を定義し直す形。取り出した値は、CRuby では前のメソッドのまま
- NameError・KeyError などの `ancestors`。CRuby では did_you_mean と error_highlight のモジュールが入る

- 数のクラスの計算や変換をファイルが定義し直しているときの、小数や有理数を渡す `Rational`・`Complex` と、`exception:` のある `Integer`・`Float`
- 可視性だけを変えたメソッドの `bind_call` を、そのクラスのものでないオブジェクトに呼ぶ形。前は TypeError としていたが、CRuby 4.0.4 は
  本体のあるクラスのオブジェクトに結びつけることがある（`bind` は TypeError）

このため、前に一致していたテストのうち2本（boxed_string_private_prepend_load_history.rb と rescued_exception_module_isa.rb）が対象外に変わった。

## 確かめたこと

- `harness/world_check.rb` に、ENV と RUBY_ENGINE だけのプログラムと、組み込みのクラスの作り方・数の変換・例外のクラスを足した
- この検査で、とても大きい長さの `Array.new` が、例外を起こす前に配列を作ってメモリを使い切る誤りを見つけて直した
- `tests/class_world/outside_values.rb`・`tests/class_world/core_new.rb`
