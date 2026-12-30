# ファイル・スレッドと、引数・ブロック・列挙の書き換えをやめる条件をさらに狭める（2026-12-30）

[2026-12-30-block-and-file-stops](2026-12-30-block-and-file-stops.md) の続き。書き換えの段があきらめる場所（`raise GiveUp`）を1か所ずつ、
または2か所以上まとめて効かなくすると一致まで届く Spinel のテストのうち、ファイル・IO・スレッドの 21 本と、引数・ブロック・列挙などの 7 本を見直した。
条件は外さず、正しいと言える形にだけ狭める。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| スレッドの中のファイル | どのスレッドも、作った文ですぐに待つ（`Thread.new { … }.value`、次の文の `t.join` など）ファイルだけ読む。2つのスレッドが並ぶ形や、待つ前に作った側が動く形は、これまでどおり止める |
| `class Thread`・`class Fiber`・`class BasicSocket`・`class IO::Buffer` を開いてメソッドを足す、`Fiber.include(M)` | 足す名前が、代わりのクラスにも本物にも、書き換えが中で呼ぶ名前にもないときだけ、代わりのクラスに足す。`IO::Buffer` の `size` の定義し直しは、中の計算が別の名前で大きさを読む |
| `module Cable; class Socket; …`・`class Thread::Monitor` | 別の定数。短い名前で読むところが中になければ、組み込みのクラスとは関係ない |
| `catch(:t) { … Fiber.yield … }` | だれも `throw` しないファイルなら、catch はブロックを1回動かすだけ |
| `Dir.chdir(dir, &block)` | ブロックを渡した先まで、フォルダの名前が値に入ることを伝える |
| `def open`・`def self.open` を持つ自作のクラス | 受け手のない `open(…)` がなければ、Kernel#open とは混ざらない |
| ファイルを開くキーワードの値に計算が2つ以上ある | 計算の順が変わらないときだけ読む |
| `Errno::X` を値として渡す（`make(Errno::ENOENT)`・`[Errno::ENOENT, …].each`） | 文を補うところを、代わりのクラスの `initialize` に移す。nil と String のほかの値を `new` に渡したら対象外で止める |
| `Errno::X::Errno`・`Errno::X.name`、`Process::CLOCK_…` のメソッド、Errno と関係のない `defined?` | そのまま答えがわかるので読む |
| `next` で進める Enumerator と、ほかのメソッドの Enumerator が一緒にある | `next` の受け手が文面からわかれば、`next` で回さないメソッドの本体は、出力や定義をしてもよい |
| 開き直した組み込みのクラスの中の `to_enum(:times)` | 組み込みのメソッドをブロックなしで呼ぶのと同じ |
| ブロックを書いた `o.public_send(:f) { … }` | private・protected を調べる文の後に、ブロックごと呼ぶ |

効果（main と比べた数、足したテストを除く）: Spinel のテストの一致 +22 本（見直した中の 19 本と、ほかに 3 本）、読めない → 対象外 2 本、
違う値と一致からの後退 0 本。
表（docs/coverage/spinel.md）は後でまとめて数え直す。

main に前からあった違う値を2種類直した。

- `Dir.tmpdir` やプロセス番号の入った文字列をブロックが返し、`yield`・`b.call` の値として表示すると、書き換えの中の印の文字が出ていた。`alias`・`send`・`define_method` などで、どの呼び出しがブロックを
  動かすかわからないファイルでは、ブロックを動かしうる所の全部を調べ、対象外で止める
- `raise Errno::ENOENT, true` の文が `true` でなく `TrueClass` になっていた。`to_str` を持つオブジェクトを渡すと、TypeError になっていた（これは対象外で止める）

Spinel のバグの下書きを1件足した（開き直した Array・String の中の、受け手のない `to_enum` が NoMethodError になる）。

## 残り（どれも読まないか、対象外で止まる）

- クラスの `[]` と Hash の `[]` のどちらかになる、ブロックつきの `v["a"] { … }`（`poly_aref_class_method_block`）。演算子の関数がブロックを渡せない
- `to_a(*a, &b)` を持つ Enumerable（`poly_iter_to_a_params`）、`&blk` を受け取る Proc をまた `&` で渡す形（`proc_call_block_parameter_values`）
- 切り替わる順の調べを3か所以上で外さないと届かないスレッドのテスト 4 本（`mutex_synchronize_poly`・`thread_yield_handle_and_ensure`・
  `fiber_storage_gc_keep`・`yield_beside_block_param_value`）と、`block_tail_prelude_inside`・`dyn_ref_class_sources`・`root_private_word_io`
- `kw_splat_boxed_to_hash`（条件を外すと違う値になるテストが 6 本ある）、`enum_reopen_builtin_unowned_names`（組み込みクラスの開き直しの残り）
- `errno_class_values` は、プログラムが書く前のファイルがあるかどうかで結果が変わるので、対象外で止まる

## 検査

- `harness/thread_file_stop_check.rb`（`make check` の `thread-file-stop-check`、15 種類）: 狭めた条件の境目の両側を作るランダムなプログラムを、
  CRuby と意味論で比べる
- `tests/programs/` の `io_stop_*.rb` 15 本と `spinel_bug_core_to_enum.rb`、順によるので止まる `tests/thread_order/` の 3 本
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
