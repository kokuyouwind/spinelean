# フックとクラスの本体で止まるテストを減らす（2026-12-30）

書き換えの段が途中でやめる条件（`raise GiveUp`）のうち、フック・条件の中の定義・モジュールの値・入れ子の名前に関わるもの（39 か所、Spinel のテスト 63 本）を、
正しく言える範囲に狭める。条件はほかの違う値を防いでいるので、外さない。`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 止まっていた形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `base.class_eval { if …; def self.f …; end }`、同じ名前のモジュールの `base.extend(ClassMethods)`、フックの中の `super` | ほかの読み方が全部だめなときだけ、フックの本体を動くところの文に書き下した文面で読む（読み方 `hooks`） | `ast.rb`、`source_rewrite_hook_bodies.rb`（`HookWritePass`） |
| 入れ子の名前を持つファイルの `%`・`+`・`to_sym` | 引数がふつうの値なら、クラスの仮の名前は文字列に出ない | `source_rewrite_namespaces.rb` |
| 本体の定数で決まる `V::RE`、組み込みのクラスと同じ名前の入れ子のクラス | 祖先に同じ名前の定数がなければ、行き先は1つ | 同じファイル |
| `module_function` の写しが呼ぶ、2度以上開いたクラス | どの本体にも include・extend・prepend がなければ、開き直しても行き先は変わらない | `source_rewrite_modules.rb` |
| 条件の中の、組み込みのクラスの def と `class Module` | 動いたかどうかを変数に入れて、呼び出しのところで見る | `source_rewrite_dynamic_defs.rb` |
| `class H < B` の B が、条件の中で作るクラス | B がなければ起きる NameError を、class の前の文で尋ねる | 同じファイル |
| モジュールの値の `is_a?(Module)`・`any?(Comparable)`・`const_defined?` | 答えが値の種類だけで決まる呼び出しは、そのまま送る | `source_rewrite_module_values.rb` |
| `o.public_send(:f, *a)` の f が見えないメソッド | 配列を1度だけ変数に入れて、送るところで広げる | `source_rewrite_visibility.rb` |

題材の 63 本のうち 37 本が一致になった。全体の数は PR の説明に書く。

## 厳しくした条件

モジュールの中に、条件の中で作るクラスと同じ名前の定数があるときは、どちらを指すかを決めないで止める（前は、条件の中のクラスだと決めていた）。

## `hooks` を最後の読み方にした理由

書き下した文面は長く、後の段が断る語が増える。先に試すと、いま読めているファイルが読めなくなりうる。ほかの読み方が全部だめなときだけなら、
いま読めているファイルの読み方は変わらない。

## def のとても多いファイル

PR #632 の `EarlyNamePass` が、呼び出しごとに def の並びを端から見ていたので、メソッドが約3万個のファイル（bootstraptest の
test_yjit_30k_methods）を読むのに約9分かかっていた。最後の def までに def しかないファイルは調べずに済ませ、名前の並びを引ける形（`Names`）にした。
ほかの段にも同じ書き方が4か所あり、合わせて直した。いまは約23秒。

## 直した、前からの違う値

- 入れ子のクラスと名前のない Struct のあるファイルで、バイト列の文字列を式展開に入れた `"#{x}!"` が、ASCII-8BIT でなく UTF-8 になっていた。
  名前を戻す文面が、文字列をもう1度式展開に入れていた。文字列はそのまま使う（`tests/programs/nested_binary_interpolation.rb`）

## 確かめ方

- `harness/hook_body_check.rb`（`make hook-body-check`）: 上の形を混ぜたランダムなプログラムを、CRuby と意味論で比べる
- `tests/programs/` の hook_conditional_defs.rb・hook_extend_accessors.rb・conditional_builtin_defs.rb・conditional_parent_class.rb・
  module_value_questions.rb・module_function_reopened_callee.rb

## 残り（どれも読めないか対象外）

- フックの中で `Enumerable` を extend する形、条件の中のクラスの関数をその子の本体で呼ぶ形
- `case` が呼ぶ private の `===`、`private` なメソッドの別名を `alias f initialize` で作る形、組み込みのクラスに足した可視性
- 組み込みのクラスの値（`Struct.new` のクラスを値で受けた `[]` など）に、後から足したクラスの関数
