# `Array#pack`・自作の `===`・名前を実行時に決める書き方を読む（2026-12-24）

## 決めたこと

Spinel のテストのうち「読めない」理由が1つだけのもの（2,280 本）を理由ごとに数え、`Eval.lean` を変えずにできる形を、本数の多い順にまとめて読む。
どれも、読む前の文面で、同じに動く定義と呼び出しに書き換える。意味論と定理の主張は変えない。同じに動くと文面から言い切れないファイルは、そのまま残して断る。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `xs.pack(f)`、`s.unpack("q*")` のような8バイトの整数と Float の書式 | `harness/library_sources/pack.rb` の定義の呼び出し。使う定義だけを足す | `PackPass` |
| `def ===(x)`・`def self.===(x)` | `def __sr_case_eq(x)`。`p === v` と `when p` は、p がこのメソッドを持てば呼ぶ `__sr_eqq(p, v)` | `CaseEqPass` |
| `Object.const_get(name)`・`M.const_get(name)` | ファイルの定数を名前で選ぶ関数。名前がリテラルなら定数を直接書く | `ConstGetPass` |
| `xs.inject(op)`・`xs.reduce(first, op)` | 演算子を名前で選ぶ関数と `each_entry` | `FoldPass` |
| `o.instance_variable_get(n)`・`instance_variable_set`・`instance_variable_defined?` | いちばん上のクラスに足した、変数を名前で選ぶメソッド | `ReflectionPass` |
| `o.respond_to?(m, all)` | all が真なら、組み込みの private なメソッドの一覧も見る関数 | `ReflectionPass` |
| `Hash.new { … }` の `default(k)`・`values_at`・`dig`・`gsub(/…/, h)` | 目印の中の Proc を呼ぶ関数 | `DefaultProcPass` |
| `Set.new(xs) { … }` | `Set.new(xs.map { … })` | `SetBlockPass` |

`:+`・`:@v`・`:"a b"` のような、識別子でない Symbol のリテラルは、書き換えずに `harness/ast.rb` が値として読む。

### 自作の `===`

`case … in` の値のパターンは文面を変えず、`harness/ast_pattern.rb` が `__sr_eqq` を呼ぶ形に読む。`===` を定義していないクラスには、Ruby の
`Object#===`（同じものか、`==` が真か）を `__sr_case_eq` として足す。値がそのクラスのオブジェクトのとき、意味論の `===` に行かないようにするため。
組み込みのメソッドが中で `===` を呼ぶもののうち、`any?`・`all?`・`none?`・`one?`・`grep`・`grep_v` はブロックに書き出す。

### 対象外で止めるもの

書き換えた関数は、CRuby と同じ答えを決められない値を受け取ると、意味論の対象外で止まる。値の誤りにはならない。

- pack の `p`・`P`（番地）、NaN、自作の変換（`to_int`・`to_str`）を持つ値
- ファイルにない定数の名前。ファイルのほかの場所にもある名前も、どちらが見えるかを決めない
- このファイルのクラスのオブジェクトでない値の `instance_variable_get`

## 書き換えないもの

- `pack` の `buffer:`、`case` の `===` を持つものを `rescue`・`slice_before`・ブロックつきの `grep` に渡す形
- 自作の `===` を持つモジュールを `extend` するファイル、`lazy` の `grep`、自作の `dig`・`each_entry`、`Set.new(xs) { … break … }`
- 自作の `===` を持つファイルで、`$~`・`$1` を読むメソッドの中の、正規表現のパターン
- `private`・`undef`・`alias` があるファイルの `respond_to?(m, all)`。書き換えの後では、見えなくしたメソッドを区別できない
- `private_constant`・`const_set`・`constants` があるファイルの `const_get`、継承や include をするクラスの `const_get`
- モジュールを `extend` するファイルで、モジュールのメソッドの中から自分の `instance_variable_get` を呼ぶ形

## 効果

main（d2676de6）と比べて、読んだ後の AST が変わった Spinel のテストは 350 本で、そのうち CRuby と一致するものが 49 本から 203 本になった。
一致でなくなったものはない。このとき残った不一致は3本で、どれも読めるようになって見えた、前からある意味論の誤りだった。3本とも、先に main に入った
PR #538（docs/decisions/2026-12-24-binary-keys-symbols.md）で直り、この変更が main に入った時点（ba5f2509）では一致している。

- `[3, nil].repeated_permutation(2).size` が 4 でなく 2（`poly_recv_repeated_each_index.rb`）
- 定義する前のクラスを `when Later` で見ると、NameError でなく偽（`case_when_class_never_matching_local.rb`）
- ASCII だけのバイト列の String を式展開すると、UTF-8 になる（`pack_poly_beside_class_pack.rb`）

## 確かめ方

- `harness/pack_check.rb`: 定義と CRuby を、ランダムな書式と値で直接比べる（既定は 20,000 回。作る途中で pack・unpack とも 200,000 回）。プログラムにして CRuby と意味論も比べる
- `harness/case_eq_check.rb`・`harness/reflection_check.rb`: ランダムなプログラムを CRuby と意味論で比べる。書き換えの前後ではなく意味論と比べるので、
  `ast_pattern.rb` の読み方の誤りも見つかる
- `harness/source_rewrite_check.rb` を引数なしで流し、Spinel のテストの書き換えの前後を CRuby で比べた。最初は約 130 本が違い（可視性を変えるファイルの
  `respond_to?`、private な定数の `const_get` など）、上の「書き換えないもの」を足して全部同じになった。`case … in` は文面が変わらないので、
  この検査は書き換えた後の `===` を CRuby 用に戻して動かす
- `tests/programs/` の `case_bands.rb`・`own_case_eq.rb`・`pack_formats.rb`・`access_by_name.rb`・`hash_default_readers.rb` で、CRuby・Spinel・意味論の一致を確かめた。
  `own_case_eq_spinel_bugs.rb` は Spinel のバグ（`any?(K)` が `K.===` を呼ばない）

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
