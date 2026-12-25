# 文面だけから結果が決まる書き方を読む（2026-12-25）

## 決めたこと

CRuby の bootstraptest と、Spinel のテストの読めないものを数え直し、多かったものを書き換えで読む。`Eval.lean` は変えない。

| 書き方 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `defined?(e)`・`Object.const_defined?(:X)` | 文面から決まる値か、`respond_to?`・`block_given?` で確かめる式 | `source_rewrite_defined.rb` |
| 文面の決まった `eval("…")` | その場に書いた式 | `source_rewrite_fixed_code.rb` |
| `set_trace_func(proc { })` | 何もしない文 | 同じ |
| `Proc.new(&b)`・`proc(&b)`・`class C` の中の `def C.f`・`Thread::Mutex`・`/…/o`・条件の `a..b` | 同じに動く、読める書き方 | `source_rewrite_same_forms.rb` |
| `at_exit`・`END` | [2026-12-25-exit-hooks.md](2026-12-25-exit-hooks.md) | `source_rewrite_exit_hooks.rb` |

### defined? の決め方

- 定数は、定義の文がその場所より必ず前に動くか、必ず後かを文面で見る。条件の中の定義やメソッドの中からの問い合わせでは、定義の文が動いたことをグローバル変数に覚える
- 値が決まった条件では、動かない側の枝も文面から外す。`defined?(X) ? X : 0` のように、枝の中にない定数の名前があることが多い
- `const_set`・`method_missing`・`undef` など、名前が文面に出ない定義を作りうるファイルは読まない
- 自作の `respond_to?` があるファイルでは、`defined?(o.f)` を読まない（`o.respond_to?(:f)` に直すので、自作のほうが答えてしまう）
- 固定した Spinel にない定数（`Ractor`・`RubyVM` など）は、CRuby と Spinel で答えが違うので読まない

## 直した誤り

書き換えを試すうちに、前から読んでいて CRuby と値が違うものが3つ見つかった。

| 書き方 | 前 | 直した後 |
| --- | --- | --- |
| private のメソッドを `o.f { … }` と呼ぶ | 値を返す | 読まない（ブロックのない `o.f` と同じ） |
| `class C; end` の後の `module C; end` | クラスを開き直す | `TypeError`。message が見えるファイルは読まない（前の定義の場所が入るため） |
| クラスでない定数 `A` に `A::C = 1` | 定数を作る | 読まない |

## 読まないもの

- `RUBY_VERSION`・`RUBY_ENGINE` など。CRuby と Spinel で値が違う
- `GC`・`ObjectSpace` の数。実行の環境で変わる（`GC.stress = true` は、値を使わない文だけ外す）
- `delegate`・`forwardable`・`base64`・`shellwords` などの `require`。残りのテストは細かい場合分けのものが多く、まとめて読める形が少ない。`tmpdir`・`socket` は外の環境に触る
- `binding` と、文面が実行時に決まる `eval`

## 結果

- 新しく読めたものは、bootstraptest で 234 件（最後まで一致 218、途中で意味論の対象外 16）、Spinel のテストで 38 本（一致 29、対象外 9）。違う値は 0。`at_exit` と `END` の分も含む
- 読めなくなったものは3本。1本は前から CRuby と違う値だったもの、2本は上の誤りを直して読まないことにした形
- 前から読めていたもの約 11,000 本の読み方は、`class C` でない定数の1件のほかは変わらない
- 新しい書き方の語があるテスト 1,208 本（まだ読めないものも含む）で、書き換えの前後を CRuby で比べた。`defined?` の誤りを8種類見つけて直し、流し直して全部同じになった
  - `private_constant`、`include Math` で受け継ぐ定数、`::Object::X = 1` と `self::X = 1`、`BEGIN` の中、private にしたクラスのメソッド、`$x &&= v`、`Integer("1")` など
- `harness/fixed_code_check.rb` を種を変えて流し、CRuby との違いは 0。読めたものは約 87%
