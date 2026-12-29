# frozen_string_literal: true

# bin/spinelean が「spinelean の Ruby の外」を知らせるときの説明と書き換えの案（docs/decisions/2026-12-01-balas-hints.md）。
# harness/ast.rb の Unsupported のメッセージ（「理由 (line N)」）を、日本語の説明と、いまの spinelean の Ruby で書ける形の案にする。
# 証明の外の道具で、読み方（harness/ast.rb）は変えない。案は意味論で CRuby・Spinel と一致することを
# tests/spinelean/rewrites.rb（make check の spinelean-smoke）で確かめたものだけを書く。

require_relative "ast"

module SpineleanHints
  module_function

  ROOT = File.expand_path("..", __dir__)
  EVAL_LEAN = File.join(ROOT, "lean", "SpinelSem", "Eval.lean")

  BLOCK_LIST = SpinelAst::BLOCK_SENDS.join("・")
  # Array・Range・Hash で使える Enumerable のメソッド
  ENUM_LIST = (SpinelAst::BUILTIN_ENUM_SENDS - SpinelAst::BLOCK_SENDS - SpinelAst::SENDS).join("・")

  # 組み込みメソッドごとの書き換えの案（レシーバつき）
  SEND_HINTS = {
    "step" => "ブロックつきの `step`（`(a..b).step(s) { |i| ... }`・`a.step(b, s) { |i| ... }`。Float も）と、ブロックなしの `a.step(b, s)`・`(a..b).step(s)`（ArithmeticSequence）が使えます。終わりのない `1.step`・`1.step(nil, s)` と、キーワード引数の `a.step(by: s, to: b)`・`a.step(b, by: s)` も使えます",
    "nil?" => "`x == nil` で書けます",
    # Enumerator を返すので、すぐに to_a をつけた形だけを読む（chunk も。ブロックを覚えた Enumerator はまだない）
    "chunk_while" => "`xs.chunk_while { |a, b| ... }.to_a` のように、すぐに `.to_a` をつけて配列にしてください（ブロックを覚える Enumerator はまだありません。続けて `.map { ... }` などは `.to_a` のあとに書けます）",
    "slice_when" => "`xs.slice_when { |a, b| ... }.to_a` のように、すぐに `.to_a` をつけて配列にしてください（ブロックを覚える Enumerator はまだありません。続けて `.map { ... }` などは `.to_a` のあとに書けます）",
    "chunk" => "`xs.chunk { |x| ... }.to_a` のように、すぐに `.to_a` をつけて配列にしてください（ブロックを覚える Enumerator はまだありません。続けて `.each { |k, ys| ... }` などは `.to_a` のあとに書けます）"
  }.freeze

  # Kernel のメソッド（レシーバなし）ごとの案
  KERNEL_HINTS = {
    # ブロックつきの loop は読む（ブロックなしは Enumerator を返すのでまだない）
    "loop" => "ブロックつきの `loop do ... end` が使えます（ブロックなしの `loop` はまだありません）",
    "rand" => "`rand(n)`・`Random.new(種).rand(n)`・`xs.shuffle` のように直接書いた乱数だけ読めます（docs/spinelean-spec-guide.md）",
    "gets" => "標準入力は `gets`・`$stdin.gets(chomp: true)`・`readlines`・`$stdin.read`・`$stdin.getc`・`$stdin.read(n)`・`$stdin.gets(\",\")`・値を使わない `$stdin.each_line { ... }`・`$stdin.eof?` で読めます（`$_`・`$.` を使うファイルと、`gets` という名前のメソッドを定義したファイルでは読めません。レシーバのない `gets(chomp: true)` は Spinel が断ります）"
  }.freeze

  # 意味論の対象外「C#m with n argument(s) is not in the semantics」の案（組み込みのクラスごとに使えるメソッドが違う）
  SEM_HINTS = {
    "String#<<" => "spinelean の Ruby の String は書き換えられない値なので、`s = s + t` で書けます",
    "String#split" => "区切りは String 1つまでです（`s.split`・`s.split(\",\")`。回数の上限と正規表現はまだありません）"
  }.freeze

  # 意味論の対象外の理由から案を出す（なければ nil）
  def sem_hint(reason)
    # 値を使う位置の loop が StopIteration で終わった
    if reason.start_with?("the value of loop ended by StopIteration")
      return "`x = loop do ... end` の値は、StopIteration で終わると StopIteration#result になり、意味論はまだ持ちません。値は `break v` で返すか、loop を値を使わない文にしてください"
    end
    if reason.start_with?("Enumerator#next on")
      return "Hash と、配列の each_slice・each_cons の Enumerator の next はまだありません。`to_a` で配列にしてから `each` の Enumerator の next を使えます"
    end
    if reason.include?("more readings of the clock than the input has")
      return "いまの時刻は、外から渡すナノ秒の列から読みます。ファイルの先頭に `# input: {\"clock\": [1798761600000000000]}` のように書き、`bin/spinelean add FILE.rb Module --input` で登録します（docs/spinelean-spec-guide.md）"
    end
    if reason.include?("without the name of the Ruby")
      return "RUBY_ENGINE などは処理系で違うので、外から渡す文字列の列から読みます。ファイルの先頭に `# input: {\"ruby\": [\"spinel\", \"4.0.10\"]}` のように書き、`bin/spinelean add FILE.rb Module --input` で登録します（docs/spinelean-spec-guide.md）"
    end
    if reason.include?("more random numbers than the input has")
      return "乱数の値は、外から渡す整数の列から作ります。ファイルの先頭に `# input: {\"random\": [3, 1, 4]}` のように書き、`bin/spinelean add FILE.rb Module --input` で登録します（docs/spinelean-spec-guide.md）"
    end
    return nil unless reason =~ /\A(\w+#\S+) with \d+ argument\(s\) is not in the semantics/
    SEM_HINTS[$1]
  end

  # 1つのメッセージを [説明, 案 or nil] にする
  def explain(msg)
    reason = msg.sub(/ \(line \d+\)\z/, "")
    case reason
    when /\Aparse error: (.*)\z/m
      ["Ruby として読めません: #{$1}", nil]
    when /\Amethod call (\S+) with receiver\z/
      m = $1
      ["組み込みメソッド `#{m}` は spinelean の Ruby にありません", SEND_HINTS[m] || "レシーバつきで書ける組み込みメソッドは #{SpinelAst::SENDS.join('・')} と、Array・Range・Hash の Enumerable のメソッド #{ENUM_LIST} です（クラスによって違います）"]
    when /\Ablock on (\S+?)( with arguments)?\z/
      m = $1
      ["ブロックつきの `#{m}`#{$2 ? '（引数つき）' : ''} は spinelean の Ruby にありません",
       SEND_HINTS[m] || "ブロックつきで書ける組み込みメソッドは #{BLOCK_LIST} と、Array・Range・Hash の Enumerable のメソッド #{ENUM_LIST} です"]
    when /\AThread whose result may depend/
      ["どの順に切り替わっても結果が同じだと、文面から言えないスレッドです",
       "作ってすぐに `value`・`join` で待つか、本体で外の変数・配列を書き換えず出力もしない形にして、値を `value` で受け取ってください。外への足し算は、同じ `Mutex` の `synchronize` の中の `n += 1` なら書けます。1本ずつ別の番号に書く `out[i] = x` も書けます。スレッドの間で値を渡すときは、1本が積んで1本が `pop` で取り出す `Queue` を使ってください"]
    when /\AEnumerator\.new\z/
      ["この形の `Enumerator.new` は spinelean の Ruby にありません（`y` に値を渡すだけの `Enumerator.new { |y| ... }` は読めます）",
       "`y << v` か `y.yield(v)` で値を渡し、`y` をほかに使わないでください。`next`・`peek`・`zip` を使うファイルでは、本体で出力や外の変数の書き換えもしないでください"]
    when /\Abreak in a chunk_while or slice_when block\z/
      ["`chunk_while`・`slice_when`・`chunk` のブロックの `break` はまだありません（CRuby では LocalJumpError、Spinel はコンパイルを断ります）",
       "区切るかどうかの真偽だけを返してください。途中で止めたいときは、先に `take(n)` などで配列を短くしてから区切れます"]
    when /\Ablock on (\S+) without a receiver\z/
      ["`#{$1}` はこのファイルで定義したメソッドではないので、ブロックを渡せません", nil]
    when /\AKernel method (\S+) without a receiver\z/
      m = $1
      ["Kernel のメソッド `#{m}` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`）", KERNEL_HINTS[m]]
    when /\A(print|format|sprintf|printf) without arguments\z/
      ["引数のない `#{$1}` は spinelean の Ruby にありません（`print` は `$_` を出し、`format` は ArgumentError）",
       "出す値や書式の文字列を引数に書いてください（`print x, \"\\n\"`・`format(\"%05d\", x)`）"]
    when /\Aundefined method (\S+) without a receiver\z/
      ["`#{$1}` はこのファイルで定義されていません",
       "spinelean の Ruby では、呼ぶメソッドをファイルの中で `def` で定義します（ローカル変数なら、使う前に代入してください）"]
    # レシーバなしの呼び出しの行き先（docs/decisions/2026-12-04-receiverless-calls.md）
    when /\Atop-level method name (\S+)\z/
      m = $1
      ["トップレベルのメソッド名 `#{m}` は使えません（どのオブジェクトもすでに持っている名前か、Ruby が暗黙に呼ぶ名前です。" \
       "トップレベルの `def` は Object のメソッドになるので、同じ名前の Kernel のメソッドや組み込みの値の挙動と入れ替わります）",
       "別の名前（例: `my_#{m.delete('?!')}`）にしてください"]
    when /\Amethod name (\S+) \(read as the builtin without a receiver\)\z/
      m = $1
      ["メソッド名 `#{m}` は使えません（レシーバなしの `#{m}` は、同じ名前のメソッドがあっても組み込みとして読みます）",
       "別の名前（例: `my_#{m.delete('?!')}`）にしてください"]
    when /\Acall of the top-level method (\S+) where self may have its own \S+ \((.+)\)\z/
      m, owner = $1, $2
      who = owner.include?("this file") ? "このファイルのクラスかモジュール" : "組み込みの #{owner} "
      ["ここでは、レシーバなしの `#{m}` をトップレベルのメソッドの呼び出しとして読めません（#{who}が同じ名前のメソッドを持っていて、" \
       "self がそのオブジェクトなら Ruby はそちらを呼びます）",
       "トップレベルのメソッドを別の名前にしてください"]
    when /\Acall of the builtin (\S+) where self may have its own \S+ \((.+)\)\z/
      m, owner = $1, $2
      who = owner.include?("this file") ? "このファイルのクラスかモジュール" : "組み込みの #{owner} "
      ["ここでは、レシーバなしの `#{m}` を組み込みの `#{m}` として読めません（#{who}が同じ名前のメソッドを持っていて、" \
       "self がそのオブジェクトなら Ruby はそちらを呼びます）",
       "クラスやモジュールのメソッドを別の名前にしてください"]
    # docs/decisions/2026-12-02-symbol-const-masgn.md で Symbol・定数・多重代入が入った。残るのはその外の形
    when /\APrism::ConstantPathNode\z/
      ["`A::B` の形の定数（`RbConfig::SIZEOF` など。Float の定数と `Math::PI`・`Math::E` は書けます）はまだありません", "トップレベルに `LIMIT = 10` のように代入した定数を使ってください"]
    when /\APrism::Constant(Operator|Or|And)WriteNode\z/
      ["定数への複合代入（`X += 1`・`X ||= 1`）はまだありません", "定数は1回だけ代入できます。変わる値はローカル変数にしてください"]
    when /\Aconstant (\S+) that is not assigned in this file\z/
      ["定数 `#{$1}` はこのファイルで代入していません（組み込みの定数はまだありません）",
       "spinelean の Ruby では、使う定数をトップレベルで `#{$1} = ...` と代入します"]
    when /\A(\S+) before its definition in a nested scope\z/
      ["入れ子のモジュールやクラスの中で、クラス `#{$1}` を、定義より前に動くかもしれないところで使っています", "クラスの定義を、ほかの文より前に書いてください"]
    when /\Arescue (\S+) before its definition\z/
      ["例外クラス `#{$1}` を、定義より前に動くかもしれない `rescue` に書いています", "例外クラスの定義を、ほかの文より前に書いてください"]
    when /\Aa class value in a program that defines self\.(\S+)\z/
      ["クラスの関数 `self.#{$1}` を定義したプログラムでは、`x.class` やクラスの値をまだ読めません", "クラスの関数を別の名前にしてください"]
    when /\Aconstant (\S+) that names a class or a builtin constant\z/
      ["`#{$1}` はクラスか組み込みの定数の名前なので、定数の名前にできません", "別の名前にしてください"]
    when /\Amultiple assignment whose value is used\z/
      ["多重代入の値（右辺の配列）を使う形のうち、この形はまだありません（メソッドやブロックの最後の多重代入など）",
       "多重代入の次の行に、返したい値を書いてください（例: `a, b = b, a` の次に `[a, b]`）"]
    when /\Asplat in multiple assignment\z/
      ["`*` を使う多重代入（`a, *rest = xs`）のうち、この形はまだありません", "`xs[0]` のような添字で1つずつ取り出してください"]
    when /\Amultiple assignment target Prism::(\w+)\z/
      ["左辺に変数でないもの（`xs[i]`・`obj.x`・`(a, b)`）を書く多重代入のうち、この形はまだありません",
       "一時変数を使って1つずつ代入してください（`t = xs[i]`、`xs[i] = xs[j]`、`xs[j] = t`）"]
    when /\Asymbol :(.*) \(names starting with % are reserved\)\z/
      ["`%` で始まる2文字以上の Symbol は、内部で使う名前と重なるのでまだありません", "別の名前にするか、String で表してください"]
    when /\Asymbol with invalid bytes\z/
      ["正しくない UTF-8 の Symbol はまだありません", "String で表してください"]
    when /\APrism::InterpolatedSymbolNode\z/
      ["式展開を含む Symbol（`:\"a\#{x}\"`）はまだありません", "`\"a\#{x}\".to_sym` で書けます"]
    # docs/decisions/2026-12-02-open-class-inherit.md で継承と組み込みのクラスを開く形が入った。残るのはその外の形
    when /\Asuperclass (\S+) \(only a class defined earlier in this file, or an exception class\)\z/
      ["継承できるのは、このファイルで前に定義したクラスと例外クラスです（`#{$1}` は継承できません）",
       if %w[Array Hash String Range Numeric BasicObject].include?($1)
         "`#{$1}` は、決まった形なら継承できます（docs/decisions/2026-12-24-core-bases.md）。配列などを `@x` に持つクラスにすれば、いつでも書けます"
       else
         "`#{$1}` を先に定義するか、継承せずに書いてください"
       end]
    when /\Asuperclass Prism::(\w+)\z/
      ["`class B < A` の A に書けるのはクラスの名前だけです（`A::B` や式は書けません）", nil]
    when /\Abody of the exception class (\S+) \(only an empty body\)\z/
      ["例外クラスを継承したクラス `#{$1}` の本体（`initialize`・メソッド）は、このファイルの使い方では読めません（メッセージのほかの値を受け取る組み込みの例外クラスの継承や、`backtrace`・`full_message`・`dup` などと一緒に使う形）",
       "`class #{$1} < StandardError; end` のように空にして、メッセージは `raise #{$1}, \"...\"` で渡してください"]
    when /\Aclass (\S+) defined twice\z/
      ["自分で定義したクラス `#{$1}` をこの形で開き直すことは、まだ読めません（継承するクラスの書き方が違うもの、本体に `rescue` やローカル変数があるもの、Struct で作ったクラスなど）", "1つの `class #{$1} ... end` にまとめてください"]
    when /\Asuper outside an instance method of a subclass\z/
      ["`super` は、継承したクラスのメソッドの中でだけ書けます", nil]
    when /\Asuper with a block\z/, /\Asuper inside a block or a proc\z/
      ["ブロックを渡す `super` と、ブロックの中の `super` はまだありません", nil]
    when /\Avalue of super in initialize\z/
      ["`initialize` の中の `super` の値は使えません", "`super(...)` を1つの文として書いてください"]
    when /\Aredefining the builtin method (\S+)\z/
      ["組み込みのメソッド `#{$1}` を定義し直す形はまだありません（意味論が組み込みとして扱う名前です）", "別の名前のメソッドにしてください"]
    when /\Aonly def in a reopened (\S+)\z/, /\Ainstance variable in a reopened (\S+)\z/, /\A&block parameter in a reopened (\S+)\z/,
         /\Asuperclass of a reopened (\S+)\z/
      ["組み込みのクラス `#{$1}` を開いて書けるのは、インスタンス変数と `&blk` を使わない `def` だけです", nil]
    # docs/decisions/2026-12-02-raise-rescue-defaults.md で既定引数・is_a?・raise・rescue・ensure が入った。残るのはその外の形
    # docs/decisions/2026-12-02-struct-retry.md で rescue の else・retry と Struct が入った
    when /\Abegin with else but without rescue\z/
      ["`rescue` のない `begin ... else ... end` は書けません（Ruby でも警告になる形です）", "`else` の中身を `begin` の本体の最後に書いてください"]
    when /\Aretry outside a rescue clause, or inside a block or a proc\z/
      ["`retry` は `rescue` の節の本体（ブロック・proc・メソッドの定義の中を除く）にだけ書けます", nil]
    when /\AStruct\.new outside a top-level constant/, /\AStruct\.new outside a top-level constant or a class definition\z/
      ["`Struct.new` はトップレベルの定数への代入（`P = Struct.new(:x, :y)`）か `class P < Struct.new(:x, :y)` にだけ書けます", nil]
    when /\AStruct\.new argument /, /\AStruct\.new without members\z/, /\AStruct\.new with a repeated member\z/,
         /\Ablock (argument|parameters) on Struct\.new\z/, /\Ablock on Struct\.new in a class definition\z/
      ["書ける `Struct.new` は、重ならない Symbol を1つ以上並べた形（`keyword_init:` なし）と、引数のない `do ... end` だけです", nil]
    when /\AStruct member :(\S+)\z/
      ["Struct のメンバーに `#{$1}` は使えません（識別子の名前で、Struct がすでに持つメソッドの名前でないもの）", "別の名前にしてください"]
    when /\Aredefining (\S+) in a Struct\z/
      ["Struct の中で `#{$1}` を定義し直す形はまだありません", "別の名前のメソッドにしてください"]
    when /\Ainstance variable in a Struct/
      ["Struct の中ではインスタンス変数を使えません（メンバーはインスタンス変数ではありません）", "`@x` ではなく `x`・`self.x = v` と書いてください"]
    when /\Aonly def in a Struct body\z/, /\A&block parameter in a Struct\z/
      ["Struct の本体に書けるのは、`&blk` を使わない `def` だけです", nil]
    when /\Asuperclass (\S+) made by Struct\.new\z/
      ["`Struct.new` で作ったクラス `#{$1}` を継承する形はまだありません", nil]
    # docs/decisions/2026-12-02-data-module.md で Data・module の include・Struct の to_h・members・each が入った
    when /\AData\.define outside a top-level constant/
      ["`Data.define` はトップレベルの定数への代入（`P = Data.define(:x, :y)`）か `class P < Data.define(:x, :y)` にだけ書けます", nil]
    when /\AData\.define argument /, /\AData\.define without members\z/, /\AData\.define with a repeated member\z/,
         /\Ablock (argument|parameters) on Data\.define\z/, /\Ablock on Data\.define in a class definition\z/
      ["書ける `Data.define` は、重ならない Symbol を1つ以上並べた形と、引数のない `do ... end` だけです", nil]
    when /\AData member :(\S+)\z/
      ["Data のメンバーに `#{$1}` は使えません（識別子の名前で、Data がすでに持つメソッドの名前でないもの）", "別の名前にしてください"]
    when /\Aredefining (\S+) in a Data\z/
      ["Data の中で `#{$1}` を定義し直す形はまだありません", "別の名前のメソッドにしてください"]
    when /\Ainstance variable in a Data/
      ["Data の中ではインスタンス変数を使えません（メンバーはインスタンス変数ではありません）", "`@x` ではなく `x` と書いてください"]
    when /\Aonly def in a Data body\z/, /\A&block parameter in a Data\z/
      ["Data の本体に書けるのは、`&blk` を使わない `def` と `include` だけです", nil]
    when /\A(\S+)\.new with keywords not in the member order (.+)\z/
      ["`#{$1}.new` のキーワード引数は、メンバーの順（#{$2}）に前から並べた形だけ書けます", "メンバーの順に並べ替えるか、位置の引数で書いてください"]
    # docs/decisions/2026-12-04-endless-step.md 
    when /\Astep with keywords other than to: and by:/
      ["`step` のキーワード引数は `to:` と `by:` だけです（CRuby もほかのキーは ArgumentError）", nil]
    when /\Astep with positional arguments and keywords/
      ["位置の引数とキーワード引数を混ぜた `step` は `a.step(b, by: s)` の形だけ書けます（`a.step(b, to: c)` などは CRuby も ArgumentError）", "どちらか一方の形で書いてください"]
    when /\Astep with keywords in a program that defines a step method/
      ["`step` という名前のメソッドを定義したプログラムでは、キーワード引数の `step` は書けません（どのクラスの `step` か読み分けられないため）", "位置の引数の `a.step(b, s)` で書くか、メソッドの名前を変えてください"]
    # docs/decisions/2026-12-24-builtin-keywords.md
    when "argument Prism::KeywordHashNode"
      ["このキーワード引数はまだ読めません（`random:`・`in:` など対応していないもの、受け手のメソッドが文面から決まらないもの）", "キーワード引数を使わない書き方にしてください"]
    when /\Akeyword argument /, /\Arepeated keyword argument\z/
      ["キーワード引数は `k: v`（Symbol のキーで、重ならないもの）だけ書けます", nil]
    # docs/decisions/2026-12-02-module-comparable.md でモジュールの関数・M::K・include Comparable が入った
    when /\Adef with receiver/
      ["`def` のレシーバに書けるのは、モジュール・クラスの本体の中の `self`（`def self.f`）だけです", nil]
    # docs/decisions/2026-12-13-class-consts-functions.md でクラスの定数・クラスの関数・private が入った
    when /\Adefining self\.(#{SpinelAst::HOOK_METHOD_NAMES.join("|")}) in a (?:class|module)\z/
      ["Ruby が暗黙に呼ぶフックのうち `def self.#{$1}` はまだ読めません（読めるのは、クラスの `inherited`・`method_added`・`singleton_method_added` と、モジュールの `included`・`extended`。`prepended` などは、動く所が文面から全部わかるとき）",
       "フックの本体を、自分で呼ぶ関数にしてください"]
    # docs/decisions/2026-12-23-class-hooks.md
    when /\Areturn in a top-level proc of a file with lambdas\z/
      ["トップレベルに書いた proc の `return` は、lambda のあるファイルではまだ読めません。lambda が動いている間に呼ぶと、プログラムを終えずに LocalJumpError になります", nil]
    when /\Aself\.(\S+) that mixes base\.extend or base\.class_eval with a local variable or return\z/
      ["フック `self.#{$1}` の中で、`base.extend`・`base.include`・`base.class_eval` とローカル変数・`return` を一緒に使う形はまだありません",
       "ローカル変数を使う部分を、モジュールの関数に分けてください"]
    when /\Ahook self\.included of (\S+) in a Struct or Data body\z/
      ["`self.included` を持つモジュール `#{$1}` は、Struct と Data に include できません", "ふつうのクラスに include してください"]
    when /\Ahook self\.(\S+) of (\S+) that includes or extends \S+ again\z/
      ["フック `self.#{$1}` の中で、同じモジュール `#{$2}` をまた入れる形は読めません", nil]
    when /\Alocal variable in a class body\z/
      ["クラスの本体に直接書いたローカル変数のうち、この形はまだありません（`rescue => e` や `defined?` で使うものなど）", "定数か、クラスの関数の中のローカル変数にしてください"]
    when /\Adefining self\.(\S+) in a class\z/
      ["クラスの関数に `#{$1}` という名前は使えません", "別の名前にしてください"]
    when /\Aclass function (\S+) defined twice\z/, /\Aconstant (\S+) assigned twice in class (\S+)\z/
      ["クラスの中で同じ名前の関数・定数を2回定義する形はまだありません", "どちらかの名前を変えてください"]
    when /\A&block parameter in a class function\z/
      ["クラスの関数（`def self.f`）で `&blk` を受け取る形はまだありません", nil]
    when /\A(\S+) before its definition in the body\z/
      ["本体の定数の式の中では、それより前に定義した関数だけ呼べます（`#{$1}` はまだ定義されていません）", "関数の定義を定数より前に書いてください"]
    when /\APrism::ConstantPathWriteNode\z/
      ["クラス・モジュールの定数への代入のうち、このファイルでは読めない形です（`M::K = 値` か、本体の定数が自分のクラスのオブジェクトを作る形）", "トップレベルの定数にしてください"]
    when /\A(\S+)\.new in a constant of a class body\z/, /\Acall of (\S+) in a constant of a class body\z/
      ["クラスの本体の定数の式の中では、このファイルのクラスのオブジェクトを作ったりメソッドを呼んだりする形はまだありません（`#{$1}`）",
       "トップレベルの定数にしてください"]
    when /\Aconstant (\S+) of the superclass (\S+)\z/
      ["すぐ上のクラス `#{$2}` の定数 `#{$1}` を継承して読む形はまだありません", "`#{$2}::#{$1}` と書いてください"]
    when /\Aconstant (\S+) of the included module (\S+)\z/
      ["include したモジュール `#{$2}` の定数 `#{$1}` を、名前だけで読む形はまだありません", "`#{$2}::#{$1}` と書いてください"]
    when /\Aconstant (\S+) before its assignment in the body\z/
      ["本体の定数 `#{$1}` を、代入より前の定数の式で読む形はまだありません（Ruby は外側の同じ名前の定数を読みます）", "外側の定数と違う名前にしてください"]
    when /\Acall of the private method (\S+) with a receiver\z/
      ["`private` の後に定義したメソッド `#{$1}` を、self 以外のレシーバで呼ぶ形は読みません（Ruby では NoMethodError）",
       "レシーバなしで呼ぶか、`private` の前に定義してください"]
    when /\Ainstance_of\? without a single class argument\z/
      ["`instance_of?` に書けるのは、クラスを指す名前1つだけです（クラスを入れた定数や変数はまだ渡せません）", "変数 `k` にクラスを入れているなら、`x.class == k` と書いてください（クラスでもモジュールでもない値を渡すと、Ruby では TypeError になります）"]
    when /\AArray\.new with (\d+) arguments\z/
      ["`Array.new` は `Array.new(n)`・`Array.new(n, v)`・`Array.new(n) { |i| ... }` だけ書けます", nil]
    when /\AArray\.new with a block\z/
      ["`Array.new` に渡せるのは引数1つとブロック `{ |i| ... }` だけです（`&f` で渡す形はまだありません）", "`Array.new(n) { |i| ... }` で書けます"]
    when /\AArray\.new\(n, v\) with v other than/
      ["`Array.new(n, v)` の v に書けるのはリテラル・定数・ローカル変数だけです", "`v = ...` と変数に入れてから `Array.new(n, v)` と書いてください"]
    when /\Adefining self\.(\S+) in a module\z/
      ["モジュールの関数に `#{$1}` という名前は使えません", "別の名前にしてください"]
    when /\Amodule function (\S+) defined twice\z/, /\Aconstant (\S+) assigned twice in module (\S+)\z/
      ["モジュールの中で同じ名前を2回定義する形はまだありません", "どちらかの名前を変えてください"]
    when /\Aself\.(\S+) in a module function/
      ["モジュールの関数の中の `self.#{$1}` は、同じモジュールの関数だけ呼べます", nil]
    when /\Aconstant path /
      ["`A::B` の形の定数（`RbConfig::SIZEOF` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます",
       "トップレベルに `LIMIT = 10` のように代入した定数か、モジュール・クラスの本体で代入した定数を使ってください"]
    when /\Ainclude Comparable without def <=>\z/
      ["`include Comparable` するクラスには `def <=>(other)` が要ります", "比べ方を `<=>` に書いてください（-1・0・1 か nil を返す）"]
    when /\Ainclude Comparable in (Struct|Data)/
      ["#{$1} のクラスに `include Comparable` する形はまだありません", "ふつうのクラスにしてください"]
    when /\Ainclude (\S+), which assigns instance variables, in (Struct|Data) (\S+)\z/
      ["インスタンス変数に代入するモジュール `#{$1}` は、#{$2} のクラスに include できません", "ふつうのクラスにしてください"]
    when /\Adefined\? of (\S+) \(only an instance variable\)\z/
      ["`defined?` に書けるのはインスタンス変数（`defined?(@x)`）だけです", nil]
    when /\Arespond_to\? in a program with private methods\z/
      ["このプログラムでは、`respond_to?` の答えをクラスごとの一覧から決められません（private のメソッドがあり、メソッドを途中で足すなど）", nil]
    when /\A(respond_to\?|__send__|send) with a block\z/
      ["ブロックつきの `#{$1}` は spinelean の Ruby にありません", nil]
    when /\A(respond_to\?|__send__|send) with (\d+) arguments\z/
      [$1 == "respond_to?" ? "このプログラムでは、`respond_to?` にはメソッドの名前だけを渡せます（2つめの引数の答えを、クラスごとの一覧から決められません）" : "`#{$1}` にはメソッドの名前を渡してください", nil]
    when /\Adefining (\S+) in a module\z/
      ["モジュールで `#{$1}` を定義する形はまだありません", "別の名前のメソッドにしてください"]
    when /\Aonly def and constant assignments in a module body\z/, /\A&block parameter in a module\z/, /\Ainclude inside a module\z/
      ["モジュールの本体に書いたもののうち、この形はまだありません（`&blk` を使う `def` や、後ろに書いた定義が見えるかもしれない文など）", "本体で動かす文は、呼ぶ関数や使う定数の定義より後ろに書いてください。`include`・`extend`・`module_function`・`attr_reader` と入れ子のクラスは、メソッドの一覧や定数の名前を実行時に調べる書き方（`const_get`・`ancestors` など）がファイルになければ読めます"]
    when /\A(\S+)\.new on a module\z/
      ["`#{$1}` はモジュールなので `new` できません", "クラスに `include #{$1}` して、そのクラスの `new` を使ってください"]
    when /\Ainclude (\S+) \(only Comparable, Enumerable, or a module defined earlier in this file\)\z/
      ["`include #{$1}` は、`Comparable`・`Enumerable` と、このファイルでそれより前に定義したモジュールだけ書けます", "モジュールの定義をクラスより前に書いてください"]
    # docs/decisions/2026-12-02-enumerable.md で include Enumerable が入った
    when /\Ainclude Enumerable without def each\z/
      ["`include Enumerable` するクラスには `def each` が要ります", "要素を1つずつ `yield` する `each` を書いてください"]
    when /\Aeach with parameters in a class that includes Enumerable\z/
      ["`include Enumerable` するクラスの `each` は引数をとれません", "引数は `initialize` で受け取ってインスタンス変数に入れてください"]
    when /\Ayield with two or more values in each of a class that includes Enumerable/
      ["`include Enumerable` するクラスの `each` では、`yield` に値を2つ以上渡せません", "`yield [a, b]` のように配列1つにまとめてください（ブロックの `|a, b|` で分けて受け取れます）"]
    when /\Ainclude Enumerable in (Struct|Data)/
      ["#{$1} のクラスに `include Enumerable` する形はまだありません", "ふつうのクラスにしてください"]
    when /\Ainclude without a single module name\z/, /\Aincluding the same module twice\z/
      ["`include` は、モジュールの名前を1つ書いた形を、モジュールごとに1回だけ書けます", nil]
    when /\Amodule (\S+) defines (\S+), a member of (Struct|Data) (\S+)\z/
      ["モジュール `#{$1}` のメソッド `#{$2}` が #{$3} `#{$4}` のメンバーと同じ名前です", "どちらかの名前を変えてください"]
    when /\Amodule (\S+) defined twice\z/, /\Amodule (\S+) has the name of a class\z/, /\Aclass (\S+) has the name of a module\z/
      ["モジュール `#{$1}` を開き直す形は、間の文が前の定義のメソッドを使っていると読めません。クラスと同じ名前のモジュールもまだありません", "1つの `module` にまとめてください"]
    when /\Abegin\/end while with rescue\/else\/ensure\z/
      ["`begin ... end while` に `rescue`・`ensure` をつける形はまだありません", "`while` の本体の中に `begin ... rescue ... end` を書いてください"]
    when /\Araise (\S+) \(only exception classes\)\z/, /\Arescue class (\S+) \(only builtin exception classes\)\z/
      ["`#{$1}` は例外クラスではありません",
       "組み込みの例外クラス（`ArgumentError`・`TypeError` など）か、それを継承したクラス（`class MyError < StandardError; end`）を書いてください"]
    when /\Araise with \d+ arguments\z/, /\A\S+\.new with \d+ arguments\z/
      ["この形の `raise` はまだありません（書けるのは `raise \"m\"`・`raise C`・`raise C, m`・`raise C.new(m)`・`raise e` と、`raise e` のほかに `cause: x` をつけた形）", nil]
    when /\Araise argument /
      ["`raise` の引数に `*`・`cause:` のほかのキーワード引数・ブロックは書けません", nil]
    when /\Arescue reference Prism::(\w+)\z/
      ["`rescue => ` の後ろに書けるのはローカル変数かインスタンス変数です", nil]
    when /\Adefault argument with (\S+)\z/
      ["既定引数の式に #{$1} は書けません（ブロック・proc・yield・return・例外・代入などはまだありません）", nil]
    when /\A(is_a\?|kind_of\?)\((\S+)\)\z/
      ["`#{$1}` に書けるのは組み込みのクラス（`Integer`・`String`・`Numeric` など）・組み込みの例外クラスと、このファイルで定義したクラスです（`#{$2}` は書けません）", nil]
    when /\A(is_a\?|kind_of\?) without a single class argument\z/
      ["`#{$1}` の引数はクラスの名前1つにしてください", nil]
    when /\Aparameters other than required: (.*)\z/
      ["必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（#{$1}）は、ここでは読めません",
       $1.start_with?("keyword") ? "呼び出し先（proc なら呼ぶ所の全部）が文面から決まらないと、キーワード引数は読めません。位置の引数で書いてください" : "proc の引数なら、呼ぶ所が全部文面から決まるように書くか、必須の引数だけにしてください"]
    when /\Asafe navigation\z/
      ["この形の `&.`（定数のレシーバ・複合代入 `x&.a += 1` など）はまだありません", "`x.nil?` を `if` で調べてください"]
    when /\Afor variable (\S+)\z/
      ["`for` の変数に書けるのはローカル変数（`for a, b in ...` のように並べてもよい）だけです", "`c.each { |x| @x = x; ... }` のように書いてください"]
    when /\Asplat in a for variable\z/
      ["`for` の変数に `*` は書けません", nil]
    when /\Aalias of (\S+) without a preceding def \S+ in the same body\z/
      ["`alias`・`alias_method` で写せるのは、同じクラス（トップレベルならトップレベル）の本体で前に `def #{$1}` と書いたメソッドだけです",
       "`def` のあとに `alias` を書くか、新しい名前のメソッドから `#{$1}` を呼んでください"]
    when /\Aalias of (\S+) redefined inside a statement\z/
      ["`#{$1}` を文の中（`if` の中など）で定義し直したあとの `alias` は読めません", nil]
    when /\Aalias of (\S+) whose body uses super or __method__\z/
      ["本体に `super`・`__method__` を書いたメソッドの `alias` はまだありません（写した名前でも元の名前を探すため）", nil]
    when /\Apredefined global variable (\S+)\z/
      ["Ruby があらかじめ定める `#{$1}` はまだありません", "自分で名前をつけたグローバル変数（`$count` など）は書けます"]
    when /\Anon-ASCII string\z/
      ["ASCII 以外の文字を含む文字列はまだありません", nil]
    when /\Aclass (\S+) reopens a builtin constant\z/
      ["`#{$1}` は Ruby の組み込みの名前なので、クラス名にできません", "別の名前にしてください"]
    else
      [reason, nil]
    end
  end

  def line_of(msg) = msg[/\(line (\d+)\)\z/, 1]&.to_i

  # --- 意味論が受け付けないクラスの定義（Eval.lean の ClassDef.ok） ---
  #
  # 予約したメソッド名・組み込みのクラス名は意味論（Lean）が決めているので、Eval.lean の定義から読む（写しを持たない）

  def lean_string_list(name)
    src = File.read(EVAL_LEAN)
    body = src[/^def #{Regexp.escape(name)} : List String :=\s*\[(.*?)\]/m, 1] or return []
    body.scan(/"((?:[^"\\]|\\.)*)"/).flatten
  end

  def reserved_method_names = (@reserved_method_names ||= lean_string_list("reservedMethodNames"))

  # 読めたプログラム（harness/ast.rb の JSON）のクラスで、意味論が受け付けない名前のメンバーを [クラス名, メンバー名, 行] で返す
  def reserved_members(source, prog)
    lines = source.lines
    # 印（ast_implicit.rb の MARK）のあるクラスには、意味論がこれらの名前を許す
    prog.select { |c| c[:t] == "class" && c[:members].none? { _1[:name] == SpinelAst::Implicit::MARK } }.flat_map do |c|
      c[:members].filter_map do |m|
        name = m[:name]
        next unless reserved_method_names.include?(name)
        line = lines.index { |l| l =~ /\A\s*def\s+#{Regexp.escape(name)}\b/ || l =~ /\A\s*attr_\w+.*:#{Regexp.escape(name)}\b/ }
        [c[:name], name, line && line + 1]
      end
    end.uniq
  end

  # 同じファイルで2度定義したクラス（再オープン）の名前
  def reopened_classes(prog)
    names = prog.select { _1[:t] == "class" && !_1[:again] }.map { _1[:name] }
    names.select { names.count(_1) > 1 }.uniq
  end
end
