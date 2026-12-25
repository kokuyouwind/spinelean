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
module FreshStrings
  module_function

  # レシーバを書き換える String のメソッド。レシーバの位置の計算した文字列（`"k#{x}" << y`）も包む
  MUTATORS = %w[<< concat prepend replace clear insert upcase! downcase!
                strip! lstrip! rstrip! chomp! chop! capitalize! swapcase! squeeze! delete_prefix! delete_suffix! delete! tr! tr_s!
                sub! gsub! reverse! succ! next! slice! append_as_bytes setbyte %utf8 encode! scrub!
                unicode_normalize!].freeze
  # 引数をしまう組み込みのメソッド（Array の push・unshift・append）。`<<` は String では引数を読むだけなので包まない
  # （包むと、ループで `s << "#{x}"` と足すたびにヒープが伸びる。Array#<< でしまった計算した文字列は書き換えのない `.str` のまま）
  STORING = %w[push unshift append].freeze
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
  FRESH_ELEMS = %w[split chars lines partition rpartition scan grapheme_clusters].freeze

  # ブロックの値を、そのまま配列の要素にするメソッド（Array.new(n) { … } も map に読む）
  COLLECTING = %w[map collect filter_map].freeze

  # ブロックに新しい String を渡す String のメソッド。引数の String を書き換えられるように、ブロックの頭で新しい String に
  # 入れ直す（`scan` が渡す組の配列や nil はそのまま。docs/decisions/2026-12-24-out-of-model.md）
  FRESH_YIELDS = %w[scan each_char each_line each_grapheme_cluster gsub sub gsub! sub!].freeze

  # program: ast.rb の JSON（Hash と Array の木）。user_methods: このファイルで定義したメソッドの名前
  # identity: 要素を同一性で比べる Set がある（書き換えるメソッドがなくても、String の同一性が見える）
  def mark(program, user_methods, identity: false)
    # String を書き換えるメソッドの呼び出しがなければ、どの String の同一性も見えないので包まない
    # （包むとヒープが伸び、ループで計算した文字列を作るプログラムが遅くなる）
    @kinds = var_kinds(program)
    @counters = counter_params(program)
    return program unless identity || mutates?(program)

    @user = user_methods
    @mutated = mutated_vars(program)
    # `xs << 0` は、配列に足すものがほとんど。そのときまで `map` の値をヒープに置くと、長い配列を作るプログラムが遅くなる
    @collects = mutates?(program) { |n| n[:name] == "<<" && n[:args].first&.fetch(:t) == "int" }
    begin
      walk(program, nil)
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

  def var_key(local, name, scope) = local ? [scope, name] : [nil, name]

  # すべてのノードと、それを囲むメソッドの定義（なければ nil）の組
  def scoped_nodes(root)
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
    when "send" then n[:name] == "%format" || joined?(n)
    else false
    end
  end

  # 変数に入れる値。String とわからない `a + b` と `s[…]` は、その変数を後で書き換えるときだけ、値が String かを実行時に見て包む:
  #   x = a + b     x = a + b; x = x.%str_new if x.is_a?(String)
  #   x = s[0, 2]   s.is_a?(String) のときだけ同じ形。配列や Hash の `[]` は、しまってある String そのものを返す
  def store(n, scope)
    value = wrap(n[:value])
    out = n.merge(value:)
    return out if !value.equal?(n[:value]) || !@mutated.include?(var_key(n[:t] == "assign", n[:name], scope))

    var = { t: n[:t] == "assign" ? "var" : "ivar", name: n[:name] }
    held = { t: "seq", first: out, second: { t: "if", cond: string?(var), then: n.merge(value: { t: "send", recv: var, name: "%str_new", args: [] }), else: var } }
    if %w[binop op_call].include?(value[:t]) && value[:op] == "+" && !@user.include?("+") then held
    elsif value[:t] == "send" && %w[[] slice].include?(value[:name]) && !@user.include?(value[:name]) && %w[var ivar].include?(value.dig(:recv, :t))
      { t: "if", cond: string?(value[:recv]), then: held, else: out }
    else out
    end
  end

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

  def wrap(n)
    return { t: "send", recv: n, name: "%str_new", args: [] } if producer?(n)
    return fresh_call(n) if fresh_call?(n, FRESH_CALLS)

    n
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

  def fresh_call(n) = n.merge(name: "%fresh", args: [{ t: "str", v: n[:name] }] + n[:args])

  # scope: 囲むメソッドの定義（scoped_nodes と同じ）
  def walk(n, scope)
    return n.map { walk(_1, scope) } if n.is_a?(Array)
    return n unless n.is_a?(Hash)

    inner = n[:t] == "def" ? n : scope
    orig = n
    n = n.transform_values { walk(_1, inner) }
    case n[:t]
    when "assign", "ivar_set" then store(n, scope)
    # メソッドの戻り値（本体の最後の式と return の値）
    when "def" then n.merge(body: tail(n[:body]) { |e| formatted?(e) || joined?(e) ? e : wrap(e) })
    # store が足した並びは、前の文と同じ深さに並べる（入れ子の並びは、Lean の読める文面にできない）
    when "seq" then orig[:first][:t] == "seq" ? n : chain(n[:first], n[:second])
    when "return" then n.merge(value: wrap(n[:value]))
    when "yield", "call", "new", "call_proc", "call_block" then n.merge(args: n[:args].map { wrap(_1) })
    when "array" then n.merge(elems: n[:elems].map { wrap(_1) })
    # Hash のリテラルの要素は [既定値, キー, 値, キー, 値, ...]。値だけを包む
    when "hash" then n.merge(elems: n[:elems].each_with_index.map { |e, i| i >= 2 && i.even? ? wrap(e) : e })
    when "send" then fresh_call?(n, FRESH_ELEMS) ? fresh_call(n) : send_node(n, array_recv?(orig[:recv], scope))
    when "send_block" then send_node(fresh_params(fresh_body(n)), false)
    when "send_proc" then send_node(n, false)
    else n
    end
  end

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

  # 値を配列にしまうブロックの値（`xs.map { |x| x + "!" }`・`xs.map(&:upcase)`）
  def fresh_body(n)
    @collects && COLLECTING.include?(n[:name]) && !@user.include?(n[:name]) ? n.merge(body: tail(n[:body]) { element(_1) }) : n
  end

  # Symbol や Integer も持つ名前は、受け手が変数なら String かを実行時に見る。ほかの受け手は包まない
  def element(n)
    return wrap(n) unless fresh_call?(n, MIXED_NAMES) && !scalar?(n[:recv])

    n[:recv][:t] == "var" ? { t: "if", cond: string?(n[:recv]), then: fresh_call(n), else: n } : n
  end

  # `each_line(nil)` は受け手そのものを渡すことがあるので、`each_line` は引数のない形だけ
  def fresh_params(n)
    return n unless n[:recv] && FRESH_YIELDS.include?(n[:name]) && !@user.include?(n[:name]) && (n[:name] != "each_line" || n[:args].empty?)

    fresh = n[:params].map do |x|
      v = { t: "var", name: x }
      { t: "if", cond: { t: "is_a", recv: v, class: "String" },
        then: { t: "assign", name: x, value: { t: "send", recv: v, name: "%str_new", args: [] } }, else: { t: "nil" } }
    end
    n.merge(body: fresh.reverse.reduce(n[:body]) { |b, a| { t: "seq", first: a, second: b } })
  end

  def send_node(n, array)
    args = n[:args]
    args =
      if n[:name] == "[]=" then args[0..-2] + [wrap(args[-1])]
      elsif STORING.include?(n[:name]) || @user.include?(n[:name]) then args.map { wrap(_1) }
      # 配列とみなせるレシーバへの `a << x.to_s` の x.to_s（Array#<< ではしまう）
      elsif n[:name] == "<<" && array then args.map { fresh_call?(_1, FRESH_CALLS) ? fresh_call(_1) : _1 }
      else args
      end
    n = n.merge(args:)
    MUTATORS.include?(n[:name]) ? n.merge(recv: wrap(n[:recv])) : n
  end
end
