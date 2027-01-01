# frozen_string_literal: true

# 計算で作った文字列を、値がしまわれる位置で書き換えできる String にする（docs/decisions/2026-12-07-fresh-strings.md）。
#
# 式展開 `"a#{b}"` と、片方の辺が文字列の `+`・`*`（`name + "="`・`"-" * 3`）、`format` の結果は、いつも新しい String で、
# ほかのどこからも指されていない。意味論は書き換えのない値 `.str` を書き換えさせないので、そのままでは `line = name + "="; line << "x"`
# が意味論の対象外になる。そこで、こうした式が値をしまう位置（代入・引数・配列の要素など）にあるとき、
# リテラルに書いた `+"..."` と同じ内部のメソッド `%str_new`（同じ中身の新しい書き換えできる String）で包む。
#
# 包んでよい理由: 包む式の値は、成功すればいつも `.str` で、ほかから指されていない新しい String なので、
# 複製を作っても Ruby のプログラムからは区別できない（`+`・`*` は意味論ではユーザーのメソッドを呼ばない。
# 片方が文字列のリテラルなら、成功したときの値は String だけ）。
# 包まない位置（puts・p の引数、式展開の部分、二項演算の辺、条件など）は、値をすぐ読んで捨てるので、書き換えは見えない。
# ブロックの値も、`map` などが配列にしまうもの（COLLECTING）のほかは包まない。包まない値は書き換えのない `.str` のままなので、
# それを書き換えるプログラムは、これまでどおり意味論の対象外になる。
require_relative "string_flow"

module FreshStrings
  module_function

  # レシーバを書き換える String のメソッド。レシーバの位置の計算した文字列（`"k#{x}" << y`）も包む
  MUTATORS = %w[<< concat prepend replace clear insert upcase! downcase!
                strip! lstrip! rstrip! chomp! chop! capitalize! swapcase! squeeze! delete_prefix! delete_suffix! delete! tr! tr_s!
                sub! gsub! reverse! succ! next! slice! append_as_bytes setbyte %utf8 encode! scrub! force_encoding
                unicode_normalize!].freeze
  # 引数をしまう組み込みのメソッド（Array の push・unshift・append）。`<<` は String では引数を読むだけなので包まない
  # （包むと、ループで `s << "#{x}"` と足すたびにヒープが伸びる。Array#<< でしまった計算した文字列は書き換えのない `.str` のまま）
  STORING = %w[push unshift append].freeze
  # 引数が同じオブジェクトか、凍結しているかを調べる内部の呼び出し
  ASKS = %w[%frozen? %frozen?md %frozen?re %same %same_frozen %tag].freeze
  # そのうち、2つが同じオブジェクトかを調べるもの
  SAME_ASKS = %w[%same %same_frozen %tag].freeze
  # 値の String の同一性と凍結が、受け手のクラスとメソッドの名前で決まる組み込みのメソッド（意味論の strMade・madeO の表。
  # docs/decisions/2026-12-27-object-identity.md）
  MADE = %w[to_s id2name name inspect string [] slice pre_match post_match captures to_a values_at names keys key join chr slice! partition rpartition].freeze
  # そのうち、String を要素に持つ新しい配列を返すもの
  MADE_LISTS = %w[captures to_a values_at names keys partition rpartition].freeze
  # ブロックの1つ目の引数に、Hash のキーを渡すメソッド
  KEY_YIELDS = %w[each each_pair each_key map collect flat_map filter_map select filter reject any? all? none? count find detect sum
                  delete_if keep_if select! filter! reject! transform_keys to_h partition group_by min_by max_by sort_by each_entry].freeze
  # いつも新しい String を返す組み込みのメソッド（意味論の strFreshNames・numFreshNames。docs/decisions/2026-12-08-fresh-results.md。
  # unicode_normalize は ASCII でない文字列だけ。意味論の freshO）。
  # しまう位置で、このファイルで同じ名前のメソッドを定義していなければ `x.%fresh("g", ...)` に読む
  FRESH_CALLS = %w[upcase downcase reverse succ next to_s inspect
                   strip lstrip rstrip chomp chop capitalize swapcase squeeze chr ljust rjust center delete_prefix delete_suffix
                   delete tr tr_s sub gsub byteslice dump encode scrub unicode_normalize].freeze
  # Array・Hash も持つ名前。Array・Hash のレシーバの `%fresh` は意味論の対象外なので、レシーバが Integer・Float・String と
  # わかるとき（リテラル・式展開と、`times`・`upto`・`downto` のブロックの引数）だけ読み替える
  SHARED_NAMES = %w[reverse to_s inspect delete partition].freeze
  # Symbol・Integer も持ち、String でない値を返しうる名前
  MIXED_NAMES = %w[upcase downcase capitalize swapcase succ next].freeze
  COUNTERS = %w[times upto downto].freeze
  # 要素がいつも新しい String の配列を返すメソッド。要素を書き換えられるように、位置によらず `x.%fresh("split", ...)` に読む
  # `partition`・`rpartition` の真ん中は引数そのもののことがあるので、`%made` に読む
  FRESH_ELEMS = %w[split chars lines scan grapheme_clusters].freeze

  # ブロックの値を、そのまま配列の要素にするメソッド（Array.new(n) { … } も map に読む）
  COLLECTING = %w[map collect filter_map].freeze

  # ブロックに新しい String を渡す String のメソッド。引数の String を書き換えられるように、ブロックの頭で新しい String に
  # 入れ直す（`scan` が渡す組の配列や nil はそのまま。docs/decisions/2026-12-24-out-of-model.md）
  FRESH_YIELDS = %w[scan each_char each_line each_grapheme_cluster gsub sub gsub! sub!].freeze

  # program: ast.rb の JSON（Hash と Array の木）。user_methods: このファイルで定義したメソッドの名前
  # sets: 要素を同一性で比べる Set がある（書き換えるメソッドがなくても、String の同一性が見える）
  # literals: 同一性か凍結が見えうるリテラルの読み方（ast.rb の literals_as）
  # plus: リテラルでない x への `+x` があるか。CRuby の `+x` は、x が Symbol#to_s の値なら、凍結していなくても写しを返す
  # names: 名前（`C.name`・`:a.name`）か encoding の変換があるか。Spinel でも、ASCII だけの String が US-ASCII のことがある
  # core: 組み込みの値かクラスの値への呼び出しで動きうる定義の名前。large: 何万回も回る繰り返しがありうる。
  # busy: 千回ほど回る繰り返しがありうる（同一性と凍結を調べないなら、全部は包まない）
  # ends: Range の端の String を取り出しうる（端は値になると同一性がなくなる）
  def mark(program, user_methods, sets: false, literals: nil, foreign: method(:added?), names: false, plus: false, core: user_methods, large: false, busy: false, ends: true)
    @names = names
    @made_conv = plus ? "%made_plus" : "%made"
    @literals = literals
    @made = false
    @program = [program, nil]
    @holds = 0
    @temps = []
    # String を書き換えるメソッドの呼び出しがなければ、どの String の同一性も見えないので包まない
    # （包むとヒープが伸び、ループで計算した文字列を作るプログラムが遅くなる）
    @kinds = var_kinds(program)
    @counters = counter_params(program)
    changes = mutates?(program)
    return program unless sets || changes || asks?(program)

    # String を書き換えないプログラムでは、同一性か凍結が見えうる式だけを包む
    @narrow = !changes && !sets
    # 2つが同じオブジェクトかを調べるプログラムでは、中身の同じ凍結した String を1つにする
    # Method の値の `==` は、受け手の同一性を調べる（source_rewrite_methods.rb）
    own = program.reject { |top| top[:name] && top[:name] != "__sr_one" && foreign.call(top[:name]) }
    @same = sets || asks?(own, SAME_ASKS)
    @asks = @same || asks?(own)
    # 大きい繰り返しのあるプログラムでは、ヒープが長くなりすぎる
    @ends = ends
    @wide = !large && (@asks ? mutates?(own) : !busy && text_writes?(own))
    @core = core
    @flow = StringFlow.new(program, mutators: MUTATORS, asks: ASKS, fresh: FRESH_CALLS, added: method(:added?), asking: @asks, wide: @wide) { |r, scope| array_recv?(r, scope) }
    @user = user_methods
    @mutated = mutated_vars(program)
    # `xs << 0` は、配列に足すものがほとんど。そのときまで `map` の値をヒープに置くと、長い配列を作るプログラムが遅くなる
    @collects = mutates?(program) { |n| n[:name] == "<<" && n[:args].first&.fetch(:t) == "int" }
    begin
      out = program.map do |top|
        # 書き換えが足したものは、枝の中までは包まない（手で書いた仕様があり、読み方を変えない）
        @added = added?(top)
        walk(top, nil)
      end
      @made ? ties(out) : out
    rescue SystemStackError
      # bootstraptest には数千段に入れ子の式がある。読めないものとして知らせる
      raise SpinelAst::Unsupported, "an expression nested too deeply to read computed strings"
    end
  end

  # 入れ子の深い AST でもスタックを使わないように、手で積んで調べる。
  # 配列（リテラルや split などの結果）しか代入しない変数への `<<`（`out = []; out << x`）は Array#<< なので数えない
  # （数えると、配列に足すだけのプログラムの文字列までヒープに置き、文字列を返すメソッドの仕様が変わる）。
  # ローカル変数はメソッドの定義ごと、インスタンス変数はファイル全体で見る
  # ブロックが真を返す呼び出しも数えない
  def mutates?(root, &skip)
    scoped_nodes(root).any? do |n, scope|
      MUTATORS.include?(n[:name]) && n[:t] == "send" && !(n[:name] == "<<" && array_recv?(n[:recv], scope)) && !skip&.call(n)
    end
  end

  # ヒープの String を作る式があるか
  def heap_strings?(program)
    scoped_nodes(program).any? { |n, _| n[:t] == "send" && (%w[%str_new %fresh dup clone +@].include?(n[:name]) || (n[:name] == "%conv" && n[:args][0][:v].to_s.match?(/\A%(?:made|str_lit|fstr|lit|str)/))) } &&
      scoped_nodes(program).any? { |n, _| n[:t] == "send" && MUTATORS.include?(n[:name]) && !number?(n[:recv]) }
  end

  # 数とわかる式（`(x >> 3) << 2` の受け手）
  def number?(n) = n.is_a?(Hash) && (n[:t] == "int" || (%w[send binop op_call].include?(n[:t]) && %w[>> & | ^ ~ - / **].include?(n[:name] || n[:op])))

  # 配列にもあるメソッド
  SHARED = %w[<< concat prepend replace clear insert slice! reverse!].freeze

  # String の書き換えとみなせる呼び出しがあるか。配列にもあるメソッドは、文字列を渡すものだけを数える
  def text_writes?(root)
    mutates?(root) { |n| (n[:name] == "<<" && array_gvar?(n[:recv])) || SHARED.include?(n[:name]) && n[:args].none? { |a| %w[str interp].include?(a[:t]) } }
  end

  # 配列だけを代入するグローバル変数か（意味論では、定数 `$x` の配列の 0 番目）
  def array_gvar?(r)
    return false unless r.is_a?(Hash) && r[:name] == "[]" && (x = r.dig(:recv, :name).to_s).start_with?("$")

    scoped_nodes(@program[0]).none? { |n, _| n[:name] == "[]=" && n.dig(:recv, :name) == x && !array_value?(n[:args][-1]) }
  end

  # 式の同一性か凍結を調べる。書き換えが足したクラスとメソッドの中は数えない
  def asks?(program, names = ASKS)
    scoped_nodes(program.reject { added?(_1) && _1[:name] != "__sr_one" }).any? { |n, _| n[:t] == "send" && n[:name] == "%conv" && names.include?(n[:args][0][:v]) }
  end

  # 書き換えが足したクラスとメソッド（代わりの Time など）
  def added?(top) = top[:name].to_s.include?("__sr")

  # 変数・インスタンス変数ごとの、代入する値が配列かどうかの並び
  def var_kinds(root)
    kinds = Hash.new { |h, k| h[k] = [] }
    scoped_nodes(root).each do |n, scope|
      kinds[var_key(n[:t] == "assign", n[:name], scope)] << array_value?(n[:value]) if %w[assign ivar_set].include?(n[:t])
    end
    kinds
  end

  def array_recv?(r, scope)
    r.is_a?(Hash) &&
      (r[:t] == "array" || (%w[var ivar].include?(r[:t]) && @kinds.fetch(var_key(r[:t] == "var", r[:name], scope), [false]).all?))
  end

  # 配列を返すとみなす組み込みのメソッド（数えるかどうかを決めるだけで、外れても誤った値にはならない）
  ARRAY_MAKERS = %w[split chars map select reject filter_map sort sort_by to_a keys values zip flatten uniq
                    bytes codepoints lines partition rpartition scan].freeze

  def array_value?(v) = v.is_a?(Hash) && (v[:t] == "array" || (v[:t] == "send" && ARRAY_MAKERS.include?(v[:name])))

  # メソッドの定義は、同じものかで見分ける（中身を比べると、大きい定義のハッシュを変数ごとに計算する）
  def var_key(local, name, scope) = local ? [scope.__id__, name] : [nil, name]

  # すべてのノードと、それを囲むメソッドの定義（なければ nil）の組。プログラム全体のものは覚えておく
  def scoped_nodes(root)
    return @program[1] ||= list_nodes(root) if root.equal?(@program[0])

    list_nodes(root)
  end

  def list_nodes(root)
    out = []
    stack = [[root, nil]]
    until stack.empty?
      n, scope = stack.pop
      case n
      when Array then n.each { stack << [_1, scope] }
      when Hash
        out << [n, scope]
        inner = n[:t] == "def" ? n : scope
        n.each_value { stack << [_1, inner] }
      end
    end
    out
  end

  # 成功すればいつも新しい String になる式
  def producer?(n)
    return false unless n.is_a?(Hash)

    case n[:t]
    when "interp" then true
    when "binop", "op_call"
      (%w[+ *].include?(n[:op]) && (stringish?(n[:lhs]) || stringish?(n[:rhs]))) || formatted?(n)
    when "send" then n[:name] == "%format" || joined?(n) || (n[:name] == "%conv" && %w[%root_inspect %root_to_s].include?(n[:args][0][:v]))
    # `format` を書き換えた関数（harness/source_rewrite_format.rb）の結果も、つないで作った新しい String
    when "call" then %w[__sr_format __sr_format_all __sr_re_escape].include?(n[:name])
    else false
    end
  end

  # 変数に入れる値。String とわからない `a + b` と `s[…]` は、その変数を後で書き換えるときだけ、値が String かを実行時に見て包む:
  #   x = a + b     x = a + b; x = x.%str_new if x.is_a?(String)
  #   x = s[0, 2]   s.is_a?(String) のときだけ同じ形。配列や Hash の `[]` は、しまってある String そのものを返す
  def store(n, scope)
    # `t = s[i, n]; t << …` は、しまった後に包む（下の held）
    value = sliced?(n[:value]) && @mutated.include?(var_key(n[:t] == "assign", n[:name], scope)) ? n[:value] : wrap(n[:value])
    out = n.merge(value:)
    return out if !value.equal?(n[:value]) || !@mutated.include?(var_key(n[:t] == "assign", n[:name], scope))

    var = { t: n[:t] == "assign" ? "var" : "ivar", name: n[:name] }
    held = { t: "seq", first: out, second: { t: "if", cond: string?(var), then: n.merge(value: { t: "send", recv: var, name: "%str_new", args: [] }), else: var } }
    if %w[binop op_call].include?(value[:t]) && value[:op] == "+" && !@user.include?("+") then held
    elsif sliced?(value)
      { t: "if", cond: string?(value[:recv]), then: held, else: out }
    else out
    end
  end

  def sliced?(n) = n[:t] == "send" && %w[[] slice].include?(n[:name]) && !@user.include?(n[:name]) && %w[var ivar].include?(n.dig(:recv, :t))

  def string?(e) = { t: "is_a", recv: e, class: "String" }

  # 書き換えるメソッドの受け手になる変数・インスタンス変数
  def mutated_vars(root)
    scoped_nodes(root).filter_map do |n, scope|
      r = n[:recv]
      var_key(r[:t] == "var", r[:name], scope) if n[:t] == "send" && MUTATORS.include?(n[:name]) && r.is_a?(Hash) && %w[var ivar].include?(r[:t])
    end.uniq
  end

  # `"%d" % n`
  def formatted?(n) = %w[binop op_call].include?(n[:t]) && n[:op] == "%" && stringish?(n[:lhs])

  def joined?(n) = n[:t] == "send" && n[:name] == "join" && !n[:recv].nil? && !@user.include?("join")

  def stringish?(n) = n.is_a?(Hash) && (n[:t] == "str" || producer?(n) || (n[:t] == "send" && n[:name] == "%str_new"))

  # 計算した文字列を前から包んでいた位置のほかは、同一性か凍結が見えうる式だけを包む
  def seen(n) = @flow.seen?(n) ? wrap(n) : n

  def wrap(n)
    return n if @narrow && !@flow.seen?(n)

    case n
    # 値になりうる枝の全部。`a && b` の左が値になるのは nil か false のときだけ
    in { t: "if" } unless @added then return n.merge(then: wrap(n[:then]), else: wrap(n[:else]))
    in { t: "or" } unless @added then return n.merge(lhs: wrap(n[:lhs]), rhs: wrap(n[:rhs]))
    in { t: "and" } unless @added then return n.merge(rhs: wrap(n[:rhs]))
    in { t: "seq" } if !@added && @flow.seen?(n) then return n.merge(second: wrap(n[:second]))
    in { t: "case" } if !@added && @flow.seen?(n) then return n.merge(bodies: n[:bodies].map { wrap(_1) })
    in { t: "rescue" } if !@added && (@asks ? @flow.seen?(n) : @flow.reached?(n)) then return n.merge(body: wrap(n[:body]), handlers: n[:handlers].map { wrap(_1) })
    in { t: "str" } if @literals && (@literals != :asked || @same) && !@added && @flow.seen?(n)
      return @same ? conv("%fstr", n) : SpinelAst.frozen_str(n[:v]) if @literals == :frozen

      return literal(n)
    in { t: "neg" } | { t: "send", name: "-@" | "dedup", args: [] } if !@added && @flow.seen?(n) then return dedup(n)
    else
    end
    return { t: "send", recv: n, name: "%str_new", args: [] } if producer?(n)
    return fresh_call(n) if fresh_call?(n, FRESH_CALLS)

    !@added && @flow.seen?(n) ? loose(n) : n
  end

  # CRuby では書き換えできる新しい String、Spinel では凍結した String
  def literal(n)
    conv(@same && n[:t] == "str" ? (@literals == :asked ? "%lit_plus" : "%lit") : "%str_lit", n)
  end

  # Symbol の `to_s`
  def symbol_text(r, call)
    @made_conv == "%made_plus" ? conv(@made_conv, { t: "str", v: "to_s" }, r, call) : literal(call)
  end

  def conv(name, *args)
    @made = true
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: name }, *args] }
  end

  # `-s`・`s.dedup`。String でない値の `-@` は、そのまま
  def dedup(n)
    key = n[:t] == "neg" ? :arg : :recv
    return n if @user.include?("-@") || @user.include?("dedup") || !n[key].is_a?(Hash)
    return conv("%fstr", n[key]) if n[key][:t] == "str"

    # 引数の String をヒープに置いておかないと、凍結しているかがわからない
    held(wrap(n[key])) { |r| { t: "if", cond: string?(r), then: conv(@names ? "%dedup_any" : "%dedup", r), else: n.merge(key => r) } }
  end

  # 組み込みのメソッドの値の String を、同一性と凍結の決まった String にする
  def made(n)
    return n unless n[:t] == "send" && n[:recv].is_a?(Hash) && MADE.include?(n[:name]) && !(@wide ? @core : @user).include?(n[:name]) &&
                    n[:args].none? { _1.key?(:args) && _1[:t] == "splat" }

    held(n[:recv]) { |r| conv(@made_conv, { t: "str", v: n[:name] }, r, n.merge(recv: r)) }
  end

  # 受け手のクラスが文面からわからない呼び出し。値が書き換えられうるときだけ、実行時に受け手のクラスを見て包む
  # （docs/decisions/2026-12-25-string-receivers.md）
  # - `to_s`: 下のクラスは新しい String を返す。String は自分を返し、nil・true・false は凍結した String を返すので、そのまま。
  #   Symbol の `to_s` は、CRuby では新しい String、Spinel では凍結した String なので、リテラルと同じに読む
  # - `inspect`: 上のクラスに String と nil を足したもの
  # - ほか: String と MatchData は新しい String か nil を返す。配列や Hash は、しまってある String そのものを返す
  def loose(n)
    return { t: "send", recv: n, name: "%str_new", args: [] } if times_text?(n)
    # String の `+`・`*`・`%` は、いつも新しい String を返す
    if @asks && %w[binop op_call].include?(n[:t]) && %w[+ * %].include?(n[:op]) && !%w[int float].include?(n[:lhs][:t]) && !(n[:op] == "+" && %w[int float].include?(n[:rhs][:t])) && !@user.include?(n[:op]) && !@user.include?("coerce")
      return held(n) { |v| { t: "if", cond: string?(v), then: { t: "send", recv: v, name: "%str_new", args: [] }, else: v } }
    end
    return n unless n[:t] == "send" && n[:recv].is_a?(Hash) && n[:args].none? { _1.key?(:args) && _1[:t] == "splat" }
    return @wide ? made(n) : n if @user.include?(n[:name])

    classes = LOOSE[n[:name]] or return made(n)
    return n if %w[to_s inspect].include?(n[:name]) && !n[:args].empty?
    return n if n[:name] == "[]" && container?(n[:recv], n[:args])
    return { t: "send", recv: n, name: "%str_new", args: [] } if n[:recv][:t] == "str" && %w[delete reverse inspect].include?(n[:name])

    # MatchData に引数を2つ渡すと、配列を返す
    classes -= ["MatchData"] if n[:args].size > 1
    held(n[:recv]) do |r|
      call = n.merge(recv: r)
      # to_s と inspect は、下のクラスならいつも String を返す
      made = if %w[to_s inspect].include?(n[:name]) then { t: "send", recv: call, name: "%str_new", args: [] }
             else held(call) { |v| { t: "if", cond: string?(v), then: { t: "send", recv: v, name: "%str_new", args: [] }, else: v } }
             end
      made = { t: "if", cond: one_of(r, classes), then: made, else: @asks ? made(call) : call }
      n[:name] == "to_s" ? { t: "if", cond: one_of(r, ["Symbol"]), then: symbol_text(r, call), else: made } : made
    end
  end

  # `+x` で、x がまだ書き換えていないリテラル。CRuby でも Spinel でも、新しい String になる（docs/decisions/2026-12-25-string-receivers.md）
  def copy(n)
    held(n[:recv]) { |r| { t: "if", cond: string?(r), then: { t: "send", recv: r, name: "%str_new", args: [] }, else: n.merge(recv: r) } }
  end

  # MatchData の、値がいつも新しい String（か nil）の Hash を返すメソッド
  CAPTURES = %w[named_captures deconstruct_keys].freeze

  def captures(n)
    held(n[:recv]) do |r|
      call = n.merge(recv: r)
      v = { t: "var", name: "%fs#{@holds += 1}" }
      fresh = { t: "if", cond: string?(v), then: { t: "send", recv: v, name: "%str_new", args: [] }, else: v }
      { t: "if", cond: one_of(r, ["MatchData"]), else: call,
        then: { t: "send_block", recv: call, name: "transform_values", args: [], params: [v[:name]], locals: [v[:name]], body: fresh } }
    end
  end

  TEXTS = %w[Integer Float Array Hash Rational Complex].freeze
  LOOSE = { "to_s" => TEXTS, "inspect" => TEXTS + %w[String Symbol NilClass], "[]" => %w[String MatchData], "slice" => %w[String],
            "delete" => %w[String], "reverse" => %w[String] }.freeze

  # `x.to_s * n`・`x.to_s + y`
  def times_text?(n)
    %w[binop op_call].include?(n[:t]) && %w[+ *].include?(n[:op]) && n[:lhs][:t] == "send" &&
      %w[to_s inspect].include?(n[:lhs][:name]) && n[:lhs][:args].empty? && !@user.include?(n[:lhs][:name])
  end

  # 配列か Hash とわかる受け手。書き換えが足した変数は、配列と Hash だけを入れている
  # ブロックの引数の `x[0]`・`x[0][1]` の x は、組の配列とみなす。外れたときは、対象外で止まる
  def container?(r, args = [])
    return true if array_value?(r) || r[:t] == "hash"
    return container?(r[:recv], args) if r[:t] == "send" && r[:name] == "[]" && r[:recv].is_a?(Hash) && r[:args].map { _1[:t] } == ["int"]
    return true if r[:t] == "var" && args.map { _1[:t] } == ["int"] && @flow.block_param?(r[:name])

    %w[var ivar cvar const].include?(r[:t]) &&
      (r[:name].match?(/\A\$?__sr_/) || (vs = @flow.assigned(r[:name])).any? && vs.all? { array_value?(_1) || _1[:t] == "hash" })
  end

  def one_of(r, classes) = classes.map { |c| { t: "is_a", recv: r, class: c } }.reduce { |a, b| { t: "or", lhs: a, rhs: b } }

  # 式 e を1度だけ計算して、その値を読む式をブロックに渡す
  def held(e)
    return yield(e) if %w[var ivar cvar].include?(e[:t])

    name = "%fs#{@holds += 1}"
    @temps << name
    { t: "seq", first: { t: "assign", name:, value: e }, second: yield({ t: "var", name: }) }
  end

  # ブロックのない、レシーバのある組み込みのメソッドの呼び出しで、このファイルで同じ名前のメソッドを定義していないもの
  def fresh_call?(n, names)
    n.is_a?(Hash) && n[:t] == "send" && n[:recv] && names.include?(n[:name]) && !@user.include?(n[:name]) &&
      !(n[:name] == "gsub" && n[:args].size == 1) && # 置き換えのない `gsub(pat)` は Enumerator を返す
      (!SHARED_NAMES.include?(n[:name]) || scalar?(n[:recv]))
  end

  # Integer・Float・String とわかる式
  def scalar?(r)
    r.is_a?(Hash) && (%w[int float str interp].include?(r[:t]) || (r[:t] == "var" && @counters.include?(r[:name])))
  end

  # `n.times { |i| }`・`a.upto(b) { |i| }` などのブロックの引数（どれも Integer を受け取る）
  def counter_params(root)
    scoped_nodes(root).filter_map { |n, _| n[:params] if n[:t] == "send_block" && COUNTERS.include?(n[:name]) }
                      .flatten.select { _1.is_a?(String) }
  end

  # String を書き換えないプログラムでは、受け手が変数なら String かを実行時に見る（nil や Enumerator の `next` もありうる）
  def fresh_call(n)
    fresh = n.merge(name: "%fresh", args: [{ t: "str", v: n[:name] }] + n[:args])
    return fresh unless (@narrow || n[:name] == "next") && %w[var ivar cvar].include?(n[:recv][:t]) && n[:args].none? { _1.key?(:args) }

    { t: "if", cond: string?(n[:recv]), then: fresh, else: n }
  end

  # Spinel は中身の同じリテラルを1つの String にするので、リテラルを包んだプログラムの `equal?` は `%same_frozen` に読む
  def ties(n)
    case n
    when Array then n.map { ties(_1) }
    when Hash
      n = n.transform_values { ties(_1) }
      n[:name] == "%conv" && n[:args][0][:v] == "%same" ? n.merge(args: [{ t: "str", v: "%same_frozen" }, *n[:args].drop(1)]) : n
    else n
    end
  end

  # scope: 囲むメソッドの定義（scoped_nodes と同じ）
  def walk(n, scope)
    return n.map { walk(_1, scope) } if n.is_a?(Array)
    return n unless n.is_a?(Hash)

    out = walk_node(n, scope)
    @flow.moved(n, out)
    out
  end

  def walk_node(orig, scope)
    inner = orig[:t] == "def" ? orig : scope
    outer = @temps
    @temps = [] if orig[:locals]
    n = orig.transform_values { walk(_1, inner) }
    n = message_args(n) if @wide && !@added && n[:t] == "send"
    # 足した変数は、囲むブロックの変数にする
    n = n.merge(locals: n[:locals] + @temps) if orig[:locals]
    @temps = outer if orig[:locals]
    case n[:t]
    when "assign", "ivar_set" then store(n, scope)
    # メソッドの戻り値（本体の最後の式と return の値）
    when "def"
      n = n.merge(defaults: n[:defaults].map { seen(_1) }) if n[:defaults] && !@added
      n.merge(body: tail(n[:body]) { |e| formatted?(e) || joined?(e) ? e : wrap(e) })
    # store が足した並びは、前の文と同じ深さに並べる（入れ子の並びは、Lean の読める文面にできない）
    when "seq" then orig[:first][:t] == "seq" ? n : chain(n[:first], n[:second])
    when "return" then n.merge(value: wrap(n[:value]))
    when "masgn" then n.merge(values: n[:values].map { seen(_1) })
    when "cassign", "const_set", "next" then n.merge(value: seen(n[:value]))
    when "yield", "call", "new", "call_proc", "call_block" then n.merge(args: n[:args].map { _1[:t] == "seq" && !@added ? _1.merge(second: wrap(_1[:second])) : wrap(_1) })
    when "array" then n.merge(elems: n[:elems].map { wrap(_1) })
    # 値を読むだけの場所の String は、いまの中身にする
    when "case" then @wide && !@added ? n.merge(subject: text(n[:subject])) : n
    # 書き換えできる String の `s % nil` は、意味論が中身を読まない
    when "binop" then @wide && !@added && n[:op] == "%" && %w[nil true false].include?(n[:rhs][:t]) ? n.merge(lhs: text(n[:lhs])) : n
    when "range" then @wide && !@added && !@ends && n[:lo].is_a?(Hash) ? n.merge(lo: text(n[:lo]), hi: text(n[:hi])) : n
    # Hash のリテラルの要素は [既定値, キー, 値, キー, 値, ...]。値だけを包む
    when "hash" then n.merge(elems: n[:elems].each_with_index.map { |e, i| i >= 2 && i.even? ? wrap(e) : e })
    when "send"
      # `+("a" * 3)`
      return { t: "send", recv: n[:recv], name: "%str_new", args: [] } if @wide && n[:name] == "+@" && n[:args].empty? && !@added && !@user.include?("+@") && producer?(orig[:recv])
      return copy(n) if n[:name] == "+@" && n[:args].empty? && !@added && orig[:recv] && @flow.literal?(orig[:recv], scope)

      # 書式の引数は、中身を読むだけ
      n = n.merge(args: n[:args].map { text(_1) }) if n[:name] == "%format" && @wide && !@added && n[:args].none? { _1[:t] == "splat" }
      # `+(a || "b#{c}")`
      n = n.merge(recv: wrap(n[:recv])) if n[:name] == "+@" && n[:args].empty? && !@added && n[:recv].is_a?(Hash) && %w[or if].include?(n[:recv][:t])

      # `s[0] << "x"`
      n = n.merge(recv: wrap(n[:recv])) if @wide && !@added && MUTATORS.include?(n[:name]) && sliced?(n[:recv])

      return captures(n) if CAPTURES.include?(n[:name]) && n[:recv] && !@added && @flow.elements? && !@user.include?(n[:name])

      # `String(x)` は、String でない x の `to_s`
      if n[:name] == "%conv" && n[:args][0][:v] == "String" && @asks && !@added && @flow.seen?(orig)
        return held(n[:args][1]) { |r| conv(@made_conv, { t: "str", v: "to_s" }, r, n.merge(args: [n[:args][0], r])) }
      end

      n = n.merge(recv: made(n[:recv])) if @asks && !@added && orig[:recv].is_a?(Hash) && orig[:recv][:t] == "send" && MADE_LISTS.include?(orig[:recv][:name]) && @flow.seen?(orig[:recv])
      return made(n) if (!@narrow || @flow.elements?) && !@added && %w[partition rpartition].include?(n[:name]) && n[:recv]

      (!@narrow || @flow.elements?) && fresh_call?(n, FRESH_ELEMS) ? fresh_call(n) : send_node(n, array_recv?(orig[:recv], scope))
    when "send_block"
      if @asks && !@added && orig[:recv].is_a?(Hash) && orig[:recv][:t] == "send" && MADE_LISTS.include?(orig[:recv][:name]) && @flow.elements?
        n = n.merge(recv: made(n[:recv]))
      end
      send_node(key_param(fresh_params(fresh_body(n)), scope), false)
    when "send_proc" then send_node(n, false)
    when "raise_c" then @wide && (!@added || n[:msg][:t] == "var") ? n.merge(msg: message(n[:msg])) : n
    when "raise_v" then @wide && !@added ? n.merge(value: message(n[:value])) : n
    else n
    end
  end

  # 例外の文。例外は文の中身を写して持つ
  def message(n) = %w[str int sym nil interp].include?(n[:t]) ? n : { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%msg" }, n] }

  # 例外を作る内部の呼び出しの、文の位置
  def message_args(n)
    a = n[:args]
    i = if n[:name] == "%exc_new" then 1
        elsif n[:name] == "%exc" && %w[new raise_cause].include?(a[0][:v]) then 2
        end
    i && a[i] ? n.merge(args: [*a[0...i], message(a[i]), *a[i + 1..]]) : n
  end

  def text(n) = %w[str int float sym nil array hash].include?(n[:t]) ? n : { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%deref" }, n] }

  def chain(a, rest) = a[:t] == "seq" ? { t: "seq", first: a[:first], second: chain(a[:second], rest) } : { t: "seq", first: a, second: rest }

  # array: レシーバが配列とみなせる（array_recv?）
  # 値が本体の値になる位置の式を包む
  # 包み方は wrapper が決める。メソッドの戻り値の `xs.join`・`"%d" % n` は包まず、そのメソッドの仕様をヒープを使わずに書けるようにする
  def tail(n, &wrapper)
    return n unless n.is_a?(Hash)

    case n[:t]
    when "seq" then n.merge(second: tail(n[:second], &wrapper))
    when "if" then n.merge(then: tail(n[:then], &wrapper), else: tail(n[:else], &wrapper))
    else wrapper.call(n)
    end
  end

  # ブロックの値を、比べるか読むだけのメソッド
  READING = %w[sort_by min_by max_by minmax_by sort_by! group_by partition sum uniq sort min max each times upto downto step select reject any? all? none? count find].freeze

  # 値を配列にしまうブロックの値（`xs.map { |x| x + "!" }`・`xs.map(&:upcase)`）
  def fresh_body(n)
    return n.merge(body: tail(n[:body]) { wrap(_1) }) if @wide && !@added && !READING.include?(n[:name]) && !@user.include?(n[:name])

    @collects && COLLECTING.include?(n[:name]) && !@user.include?(n[:name]) ? n.merge(body: tail(n[:body]) { element(_1) }) : n
  end

  # Symbol や Integer も持つ名前は、受け手が変数なら String かを実行時に見る。ほかの受け手は包まない
  def element(n)
    return wrap(n) unless fresh_call?(n, MIXED_NAMES) && !scalar?(n[:recv])

    n[:recv][:t] == "var" ? { t: "if", cond: string?(n[:recv]), then: fresh_call(n), else: n } : n
  end

  # `each_line(nil)` は受け手そのものを渡すことがあるので、`each_line` は引数のない形だけ
  def fresh_params(n)
    return n if @narrow && !@flow.elements?
    return n unless n[:recv] && FRESH_YIELDS.include?(n[:name]) && !@user.include?(n[:name]) && (n[:name] != "each_line" || n[:args].empty?)

    fresh = n[:params].map do |x|
      v = { t: "var", name: x }
      { t: "if", cond: { t: "is_a", recv: v, class: "String" },
        then: { t: "assign", name: x, value: { t: "send", recv: v, name: "%str_new", args: [] } }, else: { t: "nil" } }
    end
    n.merge(body: fresh.reverse.reduce(n[:body]) { |b, a| { t: "seq", first: a, second: b } })
  end

  # Hash のキーを受け取る引数。String のキーは、凍結した写し（か、凍結した String の表のもの）
  def key_param(n, scope)
    return n unless @asks && !@added && n[:recv].is_a?(Hash) && KEY_YIELDS.include?(n[:name]) && !@user.include?(n[:name]) &&
                    (n[:params].size == 2 || n[:name].end_with?("_key", "_keys")) && @flow.asked?(n[:params][0], scope)

    name = "%fs#{@holds += 1}"
    @temps << name
    r = { t: "var", name: }
    k = n[:params][0]
    key = { t: "assign", name: k, value: conv("%made", { t: "str", v: "%key" }, r, { t: "var", name: k }) }
    { t: "seq", first: { t: "assign", name:, value: n[:recv] }, second: n.merge(recv: r, body: { t: "seq", first: key, second: n[:body] }) }
  end

  def send_node(n, array)
    args = n[:args]
    args =
      # `x.frozen?`・`x.equal?(y)`
      if n[:name] == "%conv" && ASKS.include?(args[0][:v]) then [args[0]] + args[1..].map { @literals == :asked && _1[:t] == "str" && !@added ? literal(_1) : wrap(_1) }
      # `"a#{x}".freeze` など、凍結するものは、ヒープの String でないと凍結の印を持てない
      elsif n[:name] == "%conv" && %w[%freeze %freeze_q %freeze_class].include?(args[0][:v]) && !@added then [args[0]] + args[1..].map { seen(_1) }
      elsif n[:name] == "[]=" then args[0..-2] + [wrap(args[-1])]
      elsif STORING.include?(n[:name]) || @user.include?(n[:name]) then args.map { wrap(_1) }
      # 配列とみなせるレシーバへの `a << x.to_s` の x.to_s（Array#<< ではしまう）
      # 変数の String に足すリテラルは、中身を読むだけ。配列なら、しまったリテラルの同一性は決まらないまま
      elsif n[:name] == "<<" && @wide && !@added then args.map { _1[:t] == "str" && !array && (%w[var ivar cvar].include?(n[:recv][:t]) || n[:recv][:name] == "<<") ? _1 : wrap(_1) }
      elsif n[:name] == "<<" && array then args.map { fresh_call?(_1, FRESH_CALLS) ? wrap(_1) : _1 }
      else args
      end
    n = n.merge(args:)
    # `"lit"[0] = "x"`
    return n.merge(recv: wrap(n[:recv])) if n[:name] == "[]=" && n[:recv].is_a?(Hash) && n[:recv][:t] == "str" && !@added

    # `x[i] << v` の x は、ほとんどが配列か Hash。String のときは対象外で止まる
    picked = n[:recv].is_a?(Hash) && n[:recv][:t] == "send" && n[:recv][:name] == "[]" && n[:recv][:args].size == 1
    MUTATORS.include?(n[:name]) && !picked ? n.merge(recv: wrap(n[:recv])) : n
  end
end
