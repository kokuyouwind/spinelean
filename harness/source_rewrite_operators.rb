# frozen_string_literal: true

module SourceRewrite
  # クラスに定義した演算子（`def +(o)`・`def [](i)`・`def ==(o)` など）と to_s を、ふつうの名前のメソッドと、それを呼ぶ関数に書き換える
  # （docs/decisions/2026-12-23-library-rewrite.md）。
  #
  #   class V; def +(o) = V.new(@x + o.x); end     class V; def __sr_op_plus(o) = V.new(__sr_plus(@x, o.x)); end; def __sr_plus(…) = …
  #   a + b                                        __sr_plus(a, b)
  #
  # 関数 `__sr_plus(r, a)` は、r が演算子を定義したクラスの値ならそのメソッドを、ほかなら元の演算子を呼ぶ。クラスの定義が全部すむまで何も動かない
  # ファイルでは、最後のクラスの後に1回だけ定義する。そうでなければ、先頭に「元の演算子を呼ぶだけ」の版を置き、クラスの定義が終わるたびに、
  # そのクラスを見る版に定義し直す（まだ定義していないクラスの名前を読まないように）。
  #
  # to_s は、式展開・puts・print・join・`&:to_s` も書き換える。書き換えないところ（`format` の `%s` など）で to_s を持つオブジェクトを文字列に
  # しようとすると、意味論では Object#to_s（オブジェクトの番地が入る）になり、対象外で止まる。違う出力にはならない。
  #
  # 組み込みのメソッドが中で `==` を呼ぶところ（`Array#index` など）は文面に出ないので、そういう呼び出しのあるファイルでは `==` を書き換えない。
  class OperatorPass < Pass
    include Answers
    # 値を文字列にするところの関数（to_s の結果が String であることを確かめる）と、そこから呼ぶ関数
    TEXTS = { text: [], show: %i[text], join: %i[text], times_text: %i[join], join_all: %i[text] }.freeze
    SUMS = %i[sum sum_by].freeze
    # 配列の要素を引数と `==` で比べるもの。同じオブジェクトなら `==` を呼ばない
    SEARCHES = %i[include index find_index count].freeze
    # 演算子 => 足す名前の終わり。`===` は case・grep・rescue が中で呼ぶので入れない
    NAMES = { :+ => "plus", :- => "minus", :* => "times", :/ => "divide", :% => "modulo", :** => "power", :<< => "shl", :>> => "shr",
              :& => "and", :| => "or", :^ => "xor", :< => "lt", :<= => "le", :> => "gt", :>= => "ge", :== => "eq", :[] => "aref", :[]= => "aset",
              :+@ => "uplus", :-@ => "uminus", :~ => "invert", :=~ => "match", :! => "not", :!= => "ne",
              :to_s => "to_s" }.freeze
    # `==` を定義したファイルで、一緒に定義していると書き換えないもの（Object#=== は `==` を呼ぶ）
    LEFT = %i[===].freeze
    # 呼ぶメソッドの名前・あるメソッドの一覧・呼び出しの並びを見せるもの
    REFLECTION = /\b(?:instance_methods|public_methods|singleton_methods|method_defined\?|method_added|define_method|method_missing|respond_to_missing\?|refine|TracePoint|set_trace_func|instance_method|undef_method|remove_method|undef|caller|caller_locations|backtrace|super_method|__method__|(?<![a-z_0-9)\]"]\.|def )prepend|prepend[ (]\s*[A-Z]|const_set|def\s+coerce|Module\.new|Class\.new)(?!\w)/n
    # 組み込みのメソッドのうち、中で演算子を呼ぶもの（算術は合計と範囲の歩幅、`<`・`>` は比べた結果の符号）
    INSIDE = { %i[+] => %i[sum], %i[+ - * / %] => %i[step % inject reduce], %i[< >] => %i[sort sort_by min max min_by max_by minmax minmax_by clamp bsearch sort! sort_by! between?] }.freeze
    # ブロックの答えで並べるもの
    ORDERS = %i[sort sort! min max minmax].freeze
    # 引数か要素を `==` で比べる組み込みのメソッド
    EQUALITY = %i[index find_index rindex delete assoc rassoc key value? has_value? === grep grep_v chunk <=> to_ary].freeze
    EQUALITY_ARG = %i[count any? all? none? one?].freeze

    private

    def plan
      # Struct の代わりのクラスの `==` は、書き換えずに読める（docs/decisions/2026-12-24-value-object-keys.md）
      defs = @nodes.grep(Prism::DefNode).select { |d| NAMES.key?(d.name) && !(d.name == :== && [:"Struct#{PREFIX}base", :"Range#{PREFIX}v"].include?(owner_class(d)&.name)) }
      defs += @nodes.of(Prism::AliasMethodNode, Prism::CallNode).select { |n| alias_operator(n) }
      return if defs.empty?

      # 組み込みのメソッドが中で `==` を呼びうるファイルでも、ほかの演算子は書き換えられる。残した `==` は、読む側がメソッドとして読む
      # （docs/decisions/2026-12-24-value-object-keys.md）
      [defs, defs.reject { |d| defined_operator(d) == :== }].uniq.each do |ds|
        return ds.empty? ? nil : plan_operators(ds)
      rescue GiveUp
        @edits.clear
      end
    end

    # `alias << write`・`alias_method :<<, :write` のように、クラスの本体の文で、演算子の名前を付けるもの。付ける名前のノード
    def alias_operator(n)
      new = n.is_a?(Prism::AliasMethodNode) ? n.new_name : (n.name == :alias_method && n.receiver.nil? && n.arguments&.arguments.to_a.size == 2 ? n.arguments.arguments[0] : nil)
      new if new.is_a?(Prism::SymbolNode) && NAMES.key?(new.unescaped.to_sym) && !%w[to_s ==].include?(new.unescaped) && @parent[n].is_a?(Prism::StatementsNode) && [Prism::ClassNode, Prism::ModuleNode].any? { @parent[@parent[n]].is_a?(_1) }
    end

    # 演算子を作る def か alias の、演算子の名前
    def defined_operator(d) = d.is_a?(Prism::DefNode) ? d.name : alias_operator(d).unescaped.to_sym

    def of_class?(d) = d.is_a?(Prism::DefNode) && singleton_def?(d)

    def plan_operators(defs)
      # MethodPass が書く `K.instance_method(__sr_own = :f)` は、`K#f` を直接呼ぶ形
      # `__sr_public` は、public_send で呼べない名前を並べた関数（source_rewrite_dispatch.rb）
      shown = code.gsub("instance_method(#{PREFIX}own = ", "(").sub(/def #{PREFIX}public\(n\); %w\[[^\]]*\]/n, "")
      # 引数のラベル（`undef: :replace`）と、名前を Symbol で書いた `method_defined?(:f)`（check_symbols が見る）は、呼び出しを見せない
      shown = shown.gsub(/\b(?:undef|binding|eval|refine|caller):(?=\s)/n, "").gsub(/\b(?:public_|private_|protected_)?method_defined\?\(:\w+[?!=]?(?=[),])/n, "(")
      # `def method_defined?` と、`o.send(:method_defined?, :f)`。このファイルのメソッドに付けた、組み込みと同じ名前
      shown = shown.gsub(/\bdef (?:public_|private_|protected_)?(?:method_defined\?|instance_methods|public_methods|singleton_methods)(?!\w)/n, "def ").gsub(/:(?:public_|private_|protected_)?method_defined\?, :\w+[?!=]?(?=[),])/n, ":x")
      # 同じ名前の変数。メソッドとして呼ぶところが1つでもあれば残す
      %w[instance_methods public_methods singleton_methods caller backtrace undef].each { |w| shown = shown.gsub(/(?<![.\w@$:])#{w}\b(?![?!(:])/n, "x") if variable_only?(w.to_sym) }
      raise GiveUp if shown.match?(REFLECTION) || code.match?(/:coerce\b/n)
      raise GiveUp if handed_equality?(@nodes.grep(Prism::DefNode).select { %i[respond_to? respond_to_missing?].include?(_1.name) })
      # `!~` は `=~` の否定として読む。自分で定義した `!~` は別のメソッド
      raise GiveUp if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && n.name == :!~) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "!~") }

      # 読み込んだライブラリや、別名をつけた組み込みのクラスの中の呼び出しは見えない
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[require require_relative load autoload].include?(n.name) && !harmless_require?(n) && !own_load?(n) }
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| @nodes.grep(Prism::ClassNode).any? { |c| c.name == n.name } }

      raise GiveUp if defs.any? { |d| defined_operator(d) == :to_s && of_class?(d) }

      own = defs.group_by { |d| of_class?(d) ? :singleton : :instance }
      @single = below((own[:singleton] || []).group_by { |d| owner_name(d) }.transform_values { |ds| ds.map(&:name) })
      @owners = {}
      (own[:instance] || []).each { |d| (@owners[defined_operator(d)] ||= []) << owner(d) }
      @owners.each_value(&:uniq!)
      @objects = @owners.transform_values { |os| os.map { |o| owner_constant(o) } }
      defs.each { |d| rename(d) if d.is_a?(Prism::DefNode) }
      names = defs.map { defined_operator(_1) }.uniq
      # `a.==(b, 2)` は、2つの値を比べる関数にできない
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| names.include?(n.name) && CallPass::BINARY.include?(n.name) && n.call_operator_loc && (n.name == :== && n.arguments&.arguments&.size != 1 || n.arguments&.arguments.to_a[0].is_a?(Prism::SplatNode) || n.block) }
      @nodes.each { |n| alias_owner(n) } if @owners.key?(:to_s)
      check_to_s if @owners.key?(:to_s)
      @helpers = {}
      check_symbols(names)
      check_comparable
      # クラスの値の演算子も @owners に入れてから、組み込みが中で呼ぶところを調べる
      check_class_values
      check_builtins
      check_equality if @owners.key?(:==)
      # 関数の中の `=~` が置く `$~` は、呼んだ側から見えない
      raise GiveUp if @owners.key?(:=~) && code.match?(/\$[~1-9&`'+]|\blast_match\b/n)
      @nodes.of(Prism::EmbeddedStatementsNode, Prism::EmbeddedVariableNode, Prism::CallNode).each { |n| text_call(n) if n.is_a?(Prism::EmbeddedStatementsNode) || n.is_a?(Prism::EmbeddedVariableNode) || (n.is_a?(Prism::CallNode) && !%i[puts print].include?(n.name)) } if @owners.key?(:to_s)
      @nodes.each { |n| call(n) unless @edits[n] }
      # puts・print の引数は、ほかの書き換えのあとで包む
      @nodes.grep(Prism::CallNode).each { |n| text_call(n) if %i[puts print].include?(n.name) } if @owners.key?(:to_s)
      place_helpers
      # ヒアドキュメントの中身は、それを引数にとる式を書き換えると、書き換えられない
      raise GiveUp if @nodes.any? { |h| heredoc?(h) && descendants(h).drop(1).any? { @edits[_1] } && edited_above?(h) }
    end

    def edited_above?(n)
      n = @parent[n] while n && !@edits[n]
      !n.nil? && !@heads.include?(n)
    end

    # `alias to_s name`・`alias_method :to_s, :name` も to_s を作る
    def alias_owner(n)
      new = n.is_a?(Prism::AliasMethodNode) ? n.new_name : (n.is_a?(Prism::CallNode) && n.name == :alias_method ? n.arguments&.arguments&.first : nil)
      raise GiveUp if new.is_a?(Prism::SymbolNode) && new.unescaped == "to_s" && !@owners[:to_s].include?(@parent[@parent[n]])
    end

    # 例外の message は to_s を呼ぶ。Struct・Data の to_s は番地を出さないので、書き換えない場所があると違う出力になる
    def check_to_s
      # 文字列か配列への変換が先に試される。書き出しを自分で定義していると、渡る値が変わる
      # StreamPass が書き出しを関数にした後なら、書き出す値はその関数が文字列にする
      raise GiveUp if code.match?(/\$[,;]/n) || @nodes.any? { |n| (n.is_a?(Prism::DefNode) ? n.name.to_s : (n.unescaped if n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)))&.b&.match?(/\Ato_(?:ary|str)\z/n) }
      raise GiveUp if !streams? && code.match?(/\$(?:stdout|stderr)|\bdef (?:self\.)?(?:write|print|puts)\b|\b(?:sys|p)?write(?:_nonblock)?\b/n)
      @owners[:to_s].each do |o|
        raise GiveUp if ancestors_of(o).any? { |c| CORE_ERRORS.include?(c) }

        generated = o.is_a?(Prism::ConstantWriteNode) || (o.is_a?(Prism::ClassNode) && o.superclass.is_a?(Prism::CallNode)) || o.is_a?(Prism::ModuleNode)
        raise GiveUp if generated && !streams? && code.match?(/\b(?:warn|write|\$stdout|\$stderr|STDOUT)/n)
        raise GiveUp if generated && own_code.match?(/\b(?:format|sprintf|printf|String\(|StringIO|raise|inject|reduce)|%/n)
      end
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :to_s && n.safe_navigation? }
      raise GiveUp if message_object?
    end

    # to_s を定義したクラスの値を、例外の文面に渡すか。例外の message は、名前を変える前の to_s を呼ぶ
    def message_object?
      names = @owners[:to_s].filter_map { |o| o.name if o.respond_to?(:name) }
      made = ->(x) { x.is_a?(Prism::CallNode) && x.name == :new && x.receiver.is_a?(Prism::ConstantReadNode) && names.include?(x.receiver.name) }
      held = @nodes.grep(Prism::LocalVariableWriteNode).select { |w| made.(w.value) }.map { |w| [w.name, enclosing(w, Prism::DefNode)] }
      @nodes.grep(Prism::CallNode).any? do |n|
        as = n.arguments&.arguments || []
        as = as.drop(1) if %i[raise fail].include?(n.name)
        # ErrorPass が置いた関数とクラスも、例外を作る
        next false unless %i[raise fail exception].include?(n.name) || n.name.start_with?("#{PREFIX}error", "#{PREFIX}init") || n.name == :new && n.receiver&.slice&.end_with?("#{PREFIX}error") || n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && error_class?(n.receiver.name)

        as.any? { |x| made.(x) || x.is_a?(Prism::LocalVariableReadNode) && held.any? { |name, d| name == x.name && d.equal?(enclosing(x, Prism::DefNode)) } }
      end
    end

    # 組み込みの例外クラスか、このファイルでそれを継承したクラス
    def error_class?(name, seen = [])
      return true if CORE_ERRORS.include?(name)
      return false if seen.include?(name)

      @nodes.grep(Prism::ClassNode).any? { |c| c.name == name && c.superclass.is_a?(Prism::ConstantReadNode) && error_class?(c.superclass.name, [*seen, name]) }
    end

    # StreamPass・FilePass が置いた定義（書き出す値を自分で文字列にする）を除いた文面
    def own_code
      @own_code ||= @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && stream_library?(n) }
                          .each_with_object(code.dup) { |n, out| out[n.location.start_offset, n.location.length] = " " * n.location.length }
    end

    def streams? = code.include?("class IO; def #{PREFIX}library")

    def stream_library?(c) = c.constant_path.slice.match?(/\A(?:Port|Files|FileData)__sr\b/) || (%w[IO File Dir Errno].include?(c.constant_path.slice) && c.slice.include?("def __sr_library"))

    # このファイルのクラスの親をたどった名前
    def ancestors_of(stmt)
      out = []
      while stmt.is_a?(Prism::ClassNode) && stmt.superclass.is_a?(Prism::ConstantReadNode) && !out.include?(stmt.superclass.name)
        out << stmt.superclass.name
        stmt = @nodes.grep(Prism::ClassNode).find { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && c.name == out.last }
      end
      out
    end

    def harmless_require?(n)
      a = n.arguments&.arguments&.first
      n.name == :require && a.is_a?(Prism::StringNode) && %w[set stringio].include?(a.unescaped)
    end

    # `Loader.new.load`。Ruby のファイルを読むのは、受け手のない load か `Kernel.load` だけ
    def own_load?(n) = !n.receiver.nil? && !n.receiver.is_a?(Prism::SelfNode) && !(n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)) && n.name == :load

    # name が、変数の名前としてしか出てこないか
    def variable_only?(name)
      @nodes.any? { |n| n.respond_to?(:name) && n.name == name && n.class.name.include?("LocalVariable") } &&
        @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode, Prism::DefNode).none? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) ? n.unescaped : n.name.to_s) == name.to_s }
    end

    # 演算子を持つクラス・モジュールの、トップレベルの文
    def owner(d)
      c = @parent[@parent[d]]
      raise GiveUp unless c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::BlockNode)

      stmt = c.is_a?(Prism::BlockNode) ? @parent[@parent[c]] : c
      raise GiveUp if c.is_a?(Prism::BlockNode) && !(stmt.is_a?(Prism::ConstantWriteNode) && struct_block?(stmt.value))
      raise GiveUp unless @parent[@parent[stmt]].is_a?(Prism::ProgramNode)

      name = c.is_a?(Prism::BlockNode) ? stmt.name : (c.constant_path.is_a?(Prism::ConstantReadNode) ? c.constant_path.name : raise(GiveUp))
      raise GiveUp if (CORE_NAMES.include?(name) && !(c.is_a?(Prism::ClassNode) && stream_library?(c))) || private_before?(d)
      raise GiveUp if c.is_a?(Prism::ClassNode) && c.superclass && !own_superclass?(c.superclass)
      raise GiveUp if c.is_a?(Prism::ModuleNode) && mixed_into_core?(name)
      # 本体の中で動く式は、関数がこのクラスを見る前に動く
      raise GiveUp if descendants(c).any? { |x| x.is_a?(Prism::CallNode) && NAMES.key?(x.name) && !untouched?(x.name) && enclosing(x, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode).equal?(c) && !literal?(x.receiver) }

      stmt
    end

    # このファイルのどこにも定義がなく、書き換えない演算子
    def untouched?(op) = !%i[!= !~].include?(op) && @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::SymbolNode).none? { |d| (d.is_a?(Prism::DefNode) ? d.name.to_s : d.is_a?(Prism::SymbolNode) ? d.unescaped : d.new_name.slice.delete_prefix(":")) == op.to_s }

    # 組み込みのクラスを継承していれば、元の演算子は組み込みのクラスのもの
    def own_superclass?(s)
      return struct_block?(s) if s.is_a?(Prism::CallNode)

      s.is_a?(Prism::ConstantReadNode) && (!CORE_NAMES.include?(s.name) || s.name == :Object || CORE_ERRORS.include?(s.name))
    end

    # 名前を実行時に決めて呼ぶ書き方と、組み込みの操作が中で演算子を呼ぶ書き方がないこと
    def check_builtins
      called = @nodes.grep(Prism::CallNode).map(&:name)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| LEFT.include?(n.name) } && @owners.key?(:==)
      @nodes.grep(Prism::CallNode).each { |n| sent(n) if %i[send __send__ public_send method].include?(n.name) && !n.arguments&.arguments&.first.is_a?(Prism::SymbolNode) && !last_arm?(n) }

      INSIDE.each do |ops, names|
        used = names.select { |m| m == :% ? range_step? : called.include?(m) }
        used -= %i[inject reduce] unless @nodes.grep(Prism::CallNode).any? { |n| %i[inject reduce].include?(n.name) && n.block.nil? && !@edits[n] }
        used -= [:step] if @nodes.all? { |n| !n.is_a?(Prism::CallNode) || n.name != :step || number_step?(n) || walks_numbers?(n) }
        used -= %i[step %] if ops.include?(:+) && written_ranges?
        used -= [:sum] if ops.include?(:+) && sums_readable?
        used = [] if ops.include?(:<) && signs?
        raise GiveUp if used.any? && ops.any? { @owners.key?(_1) }
      end
    end

    # 端が数でない Range は、RangeValuePass が `+` を文面に出したクラスにした後か、このファイルにない
    def written_ranges? = code.include?("class Range#{PREFIX}v") || @nodes.of(Prism::RangeNode, Prism::ConstantReadNode).none? { |n| n.is_a?(Prism::RangeNode) && !(literal?(n.left) && literal?(n.right)) || n.is_a?(Prism::ConstantReadNode) && n.name == :Range }

    # 名前が実行時に決まる `o.send(m, …)` の m を、演算子の名前なら、変えた後の名前にする関数に通す
    # （docs/decisions/2026-12-28-definition-names.md）。組み込みのメソッドが中で演算子を呼ぶ名前（`xs.send("sum")`）は、関数が対象外で止める
    def sent(n)
      a = n.arguments&.arguments&.first
      raise GiveUp if n.name == :method || a.nil? || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(n)
      raise GiveUp if @edits[n] || @edits[a] || !@single.empty? || %i[== != =~ !].any? { @owners.key?(_1) } || @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name }

      helper(:sent, 0)
      r = n.receiver
      t = r.nil? || r.is_a?(Prism::SelfNode) ? "self" : temp
      @edits[a] = -> { "#{PREFIX}sent(#{t}, #{command?(a) ? "(#{inner(a)})" : inner(a)})" }
      return if t == "self"

      # 受け手は1回だけ読む
      @edits[n] = -> { "(#{t} = #{text(r)}; #{t}#{render(r.location.end_offset, n.location.end_offset, [n.arguments, n.block].compact)})".b }
    end

    # 演算子を持つクラスごとに、名前を変える
    def sent_text(owners)
      ops = @owners.keys
      inside = INSIDE.flat_map { |k, names| k.intersect?(ops) ? names : [] }.map(&:to_s) - ops.map(&:to_s)
      hidden = %w[send __send__ public_send method public_method respond_to? inject reduce] | inside
      turns = ops.filter_map do |op|
        mine = outermost_names(owners & @objects[op])
        "return :#{op_name(op)} if s == #{op.to_s.dump} && (#{mine.map { "r.is_a?(#{_1})" }.join(" || ")})" unless mine.empty?
      end
      "def #{PREFIX}sent(r, n); return n unless n.is_a?(Symbol) || n.is_a?(String); s = \"\#{n}\"; #{turns.map { "#{_1}; " }.join}" \
        "return #{PREFIX}out_of_model(\"a send of a method that calls an operator\") if #{hidden.inspect}.include?(s); n; end"
    end

    # SendPass が名前ごとに分けた呼び出しの、最後の枝か。書き換える演算子は、どれも前の枝にあること。to_s は、なければ Object#to_s になり、
    # 対象外で止まる
    def last_arm?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::StatementsNode) && up.body.size == 2 && up.body[0].slice == SendPass::ARM

      chain = up
      chain = @parent[chain] while [Prism::ParenthesesNode, Prism::StatementsNode, Prism::ElseNode, Prism::IfNode].any? { @parent[chain].is_a?(_1) }
      text = chain.slice.b
      (@owners.keys - [:to_s]).all? { |op| text.include?(" == #{op.to_s.dump} ? ".b) }
    end

    # 端が数でない Range を代わりのクラス（RangeValuePass）にした後の `r.step(2)`。組み込みの Range に残るのは、端が数のものだけ
    def walks_numbers?(n) = generated?(n) || (code.include?("class Range#{PREFIX}v") && n.arguments&.arguments.to_a.all? { |a| number?(a) })

    # 数だけで進む `1.step(9, 2)` と `(1..9).step(2)`
    def number_step?(n)
      r = n.receiver
      r = r.body.body[0] if r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      number?(r) || r.is_a?(Prism::RangeNode) && [r.left, r.right].compact.all? { number?(_1) }
    end

    # sum を、`+` を文面に出した関数に書き換えられるか
    def sums_readable?
      return false if @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::DefNode).any? { |n| (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == :Enumerable || n.is_a?(Prism::DefNode) && %i[sum each].include?(n.name) }

      @nodes.grep(Prism::CallNode).select { _1.name == :sum }.all? do |n|
        n.receiver && !n.safe_navigation? && !heredocs_in?(n) && n.arguments&.arguments.to_a.size <= 1 && n.arguments&.arguments.to_a.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } &&
          (n.block.nil? || n.block.is_a?(Prism::BlockNode) || n.block.expression.is_a?(Prism::SymbolNode) && n.block.expression.unescaped.match?(/\A[a-z_]\w*[?!]?\z/))
      end
    end

    # 並べ替えと最大・最小は、`<=>` やブロックの答えを `> 0`・`< 0` で調べる。答えがどれも数か nil と決まるか
    def signs?
      return false if @nodes.of(Prism::AliasMethodNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::AliasMethodNode) && n.new_name.is_a?(Prism::SymbolNode) && n.new_name.unescaped == "<=>") || (n.is_a?(Prism::SymbolNode) && n.unescaped == "<=>" && !sent_name?(n)) }

      answers = @nodes.grep(Prism::DefNode).select { _1.name == :<=> }.map { |d| [d, d.body] }
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && ORDERS.include?(n.name) && n.block
        next if handed_on?(n)

        return false unless n.block.is_a?(Prism::BlockNode)

        answers << [n.block, n.block.body]
      end
      answers.all? { |d, body| sign?(body) && descendants(d).all? { |x| !(x.is_a?(Prism::ReturnNode) || x.is_a?(Prism::NextNode)) || x.arguments.nil? || (x.arguments.arguments.size == 1 && sign?(x.arguments.arguments[0])) } }
    end

    def sign?(n)
      case n
      when nil, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::ReturnNode, Prism::NextNode then true
      when Prism::StatementsNode then sign?(n.body.last)
      when Prism::ParenthesesNode, Prism::ElseNode then sign?(n.is_a?(Prism::ElseNode) ? n.statements : n.body)
      when Prism::IfNode then sign?(n.statements) && sign?(n.subsequent)
      when Prism::UnlessNode then sign?(n.statements) && sign?(n.else_clause)
      when Prism::OrNode, Prism::AndNode then sign?(n.left) && sign?(n.right)
      when Prism::CallNode
        n.name == :<=> || compares?(n) || (n.name == :-@ && sign?(n.receiver)) || (%i[nonzero? casecmp].include?(n.name) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name })
      else false
      end
    end

    # `def max(&b) = @o.max(&b)` の `&b`。ブロックは、max などをブロックつきで呼ぶところに書いてある
    def handed_on?(n)
      d = enclosing(n, Prism::DefNode)
      e = n.block.expression if n.block.is_a?(Prism::BlockArgumentNode)
      d && ORDERS.include?(d.name) && e.is_a?(Prism::LocalVariableReadNode) && d.parameters&.block&.name == e.name &&
        descendants(d).none? { |x| x.is_a?(Prism::LocalVariableWriteNode) && x.name == e.name }
    end

    # `x.__send__(:<=>, y)`
    def compares?(n) = (a = n.arguments&.arguments&.first).is_a?(Prism::SymbolNode) && a.unescaped == "<=>" && sent_name?(a)

    # Symbol n が、`x.__send__(:f, …)` の f か
    def sent_name?(n) = (c = passed_to(n)).is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(c.name) && c.arguments&.arguments&.first.equal?(n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == c.name }

    # 端が数でない Range が、`%` の受け手にならないか。どれも、書いた場所で Range でない値を返すメソッドの受け手か、組み込みの添字になる
    AWAY = %i[map flat_map select filter reject sum to_a each_with_object inject reduce filter_map include? cover? any? all? none? count min max size first last find].freeze
    def ranges_used_up?
      @nodes.grep(Prism::RangeNode).all? do |r|
        next true if literal?(r.left) && literal?(r.right)

        c = r
        c = @parent[c] while @parent[c].is_a?(Prism::ParenthesesNode) || @parent[c].is_a?(Prism::StatementsNode) && @parent[@parent[c]].is_a?(Prism::ParenthesesNode) && @parent[c].body.size == 1
        up = @parent[c]
        next true if up.is_a?(Prism::WhenNode)
        next false unless up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && !method_names.include?(up.name)

        AWAY.include?(up.name) || %i[each each_with_index reverse_each].include?(up.name) && up.block && thrown_away?(up)
      end && @nodes.grep(Prism::ConstantReadNode).none? { |k| k.name == :Range && !asked_kind?(k) }
    end

    # `x.is_a?(Range)` の Range
    def asked_kind?(k) = (up = @parent[k]).is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of?].include?(c.name)

    def thrown_away?(n) = (up = @parent[n]).is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode))

    def range_step? = !ranges_used_up? && @nodes.grep(Prism::RangeNode).any? { |n| !(literal?(n.left) && literal?(n.right)) } && @nodes.any? { |n| (n.is_a?(Prism::CallNode) && n.name == :% || n.respond_to?(:binary_operator) && n.binary_operator == :%) && !(n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::StringNode)) && !generated?(n) }

    INDEX_WRITES = [Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode].freeze

    # `K[i] ||= v`・`K[i] += v` の K が、クラスの関数の `[]` か `[]=` を持つか
    def of_single?(n) = n.receiver.is_a?(Prism::ConstantReadNode) && @single.key?(n.receiver.name) && module_constant?(n.receiver)

    # `K[i] ||= v` を `K[i] || (K[i] = v)` に。添字は1度だけ求め、値は `[]=` が返した値でなく v
    def single_write(n)
      as = n.arguments&.arguments.to_a
      raise GiveUp unless as.size == 1 && simple_index?(as[0]) && !n.safe_navigation? && n.block.nil? && %i[[] []=].all? { @single[n.receiver.name].include?(_1) }

      op = n.binary_operator if n.is_a?(Prism::IndexOperatorWriteNode)
      helper(op, 1) if op && @owners.key?(op)
      @edits[n] = lambda do
        i, v = temp, temp
        k = text(n.receiver)
        read = "#{k}.#{op_name(:[])}(#{i})"
        value = op ? apply(op, [read, "(#{text(n.value)})"]) { "#{read} #{op} (#{text(n.value)})" } : "(#{text(n.value)})"
        write = "#{v} = #{value}; #{k}.#{op_name(:[]=)}(#{i}, #{v}); #{v}"
        "(#{i} = (#{text(as[0])}); #{op ? write : "#{read} #{n.is_a?(Prism::IndexOrWriteNode) ? "||" : "&&"} (#{write})"})"
      end
    end

    def simple_index?(a) = !(a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || a.is_a?(Prism::BlockArgumentNode))

    # `def self.[]` を持つクラスの値を、名前で書いた受け手のほかに使うなら、関数 `__sr_aref` などがクラスの値も見分ける
    def check_class_values
      @boxed = false
      return if @single.empty?

      @boxed = @nodes.grep(Prism::ConstantReadNode).any? do |n|
        next false unless n.is_a?(Prism::ConstantReadNode) && @single.key?(n.name)

        up = @parent[n]
        !((up.is_a?(Prism::CallNode) && up.receiver.equal?(n)) || (up.is_a?(Prism::ClassNode) && up.constant_path.equal?(n)) || up.is_a?(Prism::ModuleNode))
      end
      # クラスの本体の `self` と、`self[…]`・`self.class[…]`
      @boxed ||= @nodes.of(Prism::CallNode, Prism::SelfNode).any? { |n| (n.is_a?(Prism::CallNode) && NAMES.key?(n.name) && class_self?(n.receiver)) || (n.is_a?(Prism::SelfNode) && class_self?(n) && !@parent[n].is_a?(Prism::DefNode)) }
      raise GiveUp if @boxed && @nodes.of(*INDEX_WRITES).any? { |n| INDEX_WRITES.any? { _1 === n } && !of_single?(n) }
      return unless @boxed

      # 開き直したクラス・モジュールの中のクラスは、関数から値で見分けられない
      raise GiveUp unless @single.keys.all? { |c| class_statement(c) }
      @single.each { |c, ops| ops.each { |op| @owners[op] = (@owners[op] || []) | [class_statement(c)] } }
    end

    def class_statement(name)
      found = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == name }
      found[0] if found.size == 1 && found[0].is_a?(Prism::ClassNode) && @parent[@parent[found[0]]].is_a?(Prism::ProgramNode)
    end

    # クラスのメソッドは、継承したクラスにもある
    def below(single)
      names = single.keys
      names.each do |name|
        @nodes.grep(Prism::ClassNode).each do |c|
          next unless c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.name == name

          raise GiveUp unless c.constant_path.is_a?(Prism::ConstantReadNode)
          single[c.name] = (single[c.name] || []) | single[name]
          names << c.name unless names.include?(c.name)
        end
      end
      single
    end

    def class_self?(r)
      return true if r.is_a?(Prism::CallNode) && r.name == :class
      return false unless r.is_a?(Prism::SelfNode)

      d = enclosing(r, Prism::DefNode)
      d.nil? || singleton_def?(d)
    end

    def struct_block?(v)
      v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[v.name] == v.receiver.name
    end

    def private_before?(d)
      @parent[d].body.any? { |s| s.location.start_offset < d.location.start_offset && s.is_a?(Prism::CallNode) && %i[private protected].include?(s.name) && s.arguments.nil? } ||
        @nodes.grep(Prism::CallNode).any? { |s| %i[private protected module_function].include?(s.name) && s.arguments && descendants(s).include?(d) }
    end

    # 組み込みのクラス（とそれを継承したクラス）が include するモジュールより、組み込みのクラスの演算子が先に見つかることがある
    def mixed_into_core?(name)
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode) && %i[include prepend extend].include?(n.name) && (n.arguments&.arguments || []).any? { |a| a.is_a?(Prism::ConstantReadNode) && a.name == name }

        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        next c.nil? || !n.receiver.is_a?(Prism::SelfNode) if n.receiver

        !(c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode)) || CORE_NAMES.include?(c.name) || (c.superclass && !own_superclass?(c.superclass))
      end
    end

    # `def self.[]` を持つクラスの名前
    def owner_name(d)
      c = d.receiver ? @parent[@parent[d]] : @parent[@parent[@parent[@parent[d]]]]
      raise GiveUp unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.constant_path.name)
      c.constant_path.name
    end

    def op_name(op) = "#{PREFIX}op_#{NAMES[op]}"

    def rename(d)
      if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
        # 親も同じ演算子を書き換える
        raise GiveUp if singleton_def?(d) || (ancestors_of(owner(d)) & (@owners[d.name] || []).filter_map { _1.name if _1.is_a?(Prism::ClassNode) }).empty?
      end

      at = d.name_loc
      @edits[d] = lambda do
        @src.byteslice(d.location.start_offset, at.start_offset - d.location.start_offset) + op_name(d.name).b +
          # `def -@` の `@` は名前に入る
          render(at.end_offset, d.location.end_offset, [d.parameters, d.body].compact)
      end
    end

    # 演算子の名前の Symbol・文字列は、alias の中にだけ書ける
    def check_symbols(names)
      @nodes.of(Prism::SymbolNode, Prism::StringNode).each do |n|
        next unless (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && names.any? { _1.to_s.b == n.unescaped.b }

        up = @parent[n]
        next if n.unescaped == "to_s" && up.is_a?(Prism::BlockArgumentNode)
        next if @edits[passed_to(n)] || symbol_call(n)
        # `%i[…].include?(x)` の要素は比べられるだけで、呼び出しに使われない
        next if up.is_a?(Prism::ArrayNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.name == :include? && c.receiver.equal?(up)

        up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
        if up.is_a?(Prism::AliasMethodNode) || (up.is_a?(Prism::CallNode) && up.name == :alias_method && up.receiver.nil?)
          # 写す元の演算子が、同じ本体で前に定義したものであること。付ける名前のほうは、ここで定義する
          raise GiveUp unless alias_operator(up).equal?(n) || @parent[up].body.any? { |s| s.is_a?(Prism::DefNode) && s.name.to_s == n.unescaped && s.location.start_offset < up.location.start_offset }
        end
        if up.is_a?(Prism::AliasMethodNode)
          @edits[n] = -> { op_name(n.unescaped.to_sym) }
        elsif up.is_a?(Prism::CallNode) && up.name == :alias_method && up.receiver.nil?
          @edits[n] = -> { ":#{op_name(n.unescaped.to_sym)}" }
        elsif up.is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(up.name) && up.arguments.arguments[0].equal?(n)
          sent(up)
        elsif up.is_a?(Prism::CallNode) && %i[send __send__ public_send method respond_to? method_defined? public_method_defined? inject reduce to_proc].include?(up.name)
          raise GiveUp
        elsif n.is_a?(Prism::SymbolNode)
          raise GiveUp if @parent[n].is_a?(Prism::BlockArgumentNode) || !symbol_value? && !unread?(n)
        end
      end
    end

    # 演算子の名前の Symbol を値として持っていても、呼び出しに使わないか（`send(x)` などは check_builtins が断る）
    def symbol_value?
      @nodes.all? do |n|
        case n
        when Prism::CallNode then n.name != :to_proc && !(n.name == :respond_to? && !n.arguments&.arguments&.first.is_a?(Prism::SymbolNode))
        when Prism::BlockArgumentNode
          e = n.expression
          e.nil? || e.is_a?(Prism::SymbolNode) || e.is_a?(Prism::LambdaNode) || (e.is_a?(Prism::LocalVariableReadNode) && enclosing(n, Prism::DefNode)&.parameters&.block&.name == e.name)
        else true
        end
      end
    end

    # `OPS = %i[<< push]` の `:<<` で、OPS がこのファイルのどこからも読まれないか
    def unread?(n)
      c = @parent[n]
      c = @parent[c] if c.is_a?(Prism::ArrayNode)
      c.is_a?(Prism::ConstantWriteNode) && !code.match?(/\b(?:const_get|const_source_location|constants|binding|eval)\b/n) && @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).none? { _1.name == c.name }
    end

    # Symbol n を引数かブロックとして受け取る呼び出し
    def passed_to(n)
      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode) || up.is_a?(Prism::BlockArgumentNode)
      up if up.is_a?(Prism::CallNode)
    end

    # `xs.inject(:+)`・`xs.inject(0, :+)`・`xs.inject(&:+)` と、`xs.map(&:-@)`
    def symbol_call(n)
      c = passed_to(n)
      op = n.unescaped.to_sym
      return false if c && @nodes.grep(Prism::DefNode).any? { |d| d.name == c.name }
      return false unless c && c.receiver && !c.safe_navigation? && op != :to_s && @owners.key?(op) && !heredocs_in?(c)

      as = c.arguments&.arguments.to_a
      by_block = @parent[n].is_a?(Prism::BlockArgumentNode)
      return false if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      fold = %i[inject reduce].include?(c.name) && usual_size(op) == 1
      return false unless fold ? (by_block ? as.size <= 1 : c.block.nil? && as.last.equal?(n) && as.size <= 2) : by_block && as.empty? && usual_size(op).zero? && %i[map collect each select filter reject all? any? none? count].include?(c.name)

      helper(op, fold ? 1 : 0)
      as -= [n]
      t, u = temp, (temp if fold)
      @edits[c] = lambda do
        "#{text(c.receiver)}.#{c.name}#{"(#{as.map { |a| argument_text(a) }.join(", ")})" if as.any?} { |#{[t, u].compact.join(", ")}| #{helper_name(op, fold ? 1 : 0)}(#{[t, u].compact.join(", ")}) }"
      end
      true
    end

    # 組み込みの操作が中で `==` を呼ぶ書き方がないこと
    def check_equality
      raise GiveUp if code.match?(/\b(?:Struct|Data|Set)\b|\beql\?|\bto_ary\b/n)
      # Hash どうしの `<=` などは値を `==` で比べる
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[< <= > >=].include?(n.name) && !literal?(n.receiver) && !literal?(n.arguments.arguments[0]) } && hashes?

      # `==` を持つクラスがどれも `<=>` も持てば、`==` を呼ぶ Object#<=> は動かない
      own_compare = @nodes.grep(Prism::DefNode).reject { |d| d.name == :<=> && descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }.group_by(&:name).values_at(:==, :<=>).map { |ds| (ds || []).select { |d| d.receiver.nil? }.map { |d| @parent[@parent[d]] } }.then { |eq, cmp| (eq - cmp).empty? }
      @nodes.of(Prism::CallNode, Prism::WhenNode, Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode).each do |n|
        case n
        when Prism::CallNode
          next if library?(n) || (n.name == :key && n.arguments.nil?) || (n.name == :<=> && (own_compare || computed_number?(n.receiver))) || search?(n) || (n.name == :=== && fixed_pattern?(n.receiver))

          # `Numeric#div` は、割る数を `0 == x` で調べる（Rational の `%`・`modulo`・`divmod`・`fdiv` も）
          raise GiveUp if n.arguments && !literal?(n.arguments.arguments[0]) && (n.name == :div || %i[% modulo divmod fdiv].include?(n.name) && code.match?(/\dr\b|\b(?:Rational|to_r|rationalize|quo)\b/n))
          raise GiveUp if ORDERS.include?(n.name) && n.block.nil? && !own_compare
          raise GiveUp if n.name == :clamp && !own_compare && n.arguments&.arguments.to_a.any? { !literal?(_1) }
          raise GiveUp if EQUALITY.include?(n.name) || (EQUALITY_ARG.include?(n.name) && n.arguments)
        when Prism::WhenNode
          # 数のパターンは CasePass が `==` に直している。残っていれば、`obj == 2` を呼ぶのに文面に出ない
          raise GiveUp if n.conditions.any? { |c| number?(c) } && !@parent[n].predicate.nil?
          raise GiveUp unless n.conditions.all? { |c| literal?(c) || c.is_a?(Prism::ConstantReadNode) || fixed_pattern?(c) }
        when Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode then raise GiveUp
        end
      end
    end

    # Comparable を include したクラスの `<` などは、モジュールや上のクラスで定義したものより Comparable のものが先に見つかる
    # （docs/decisions/2026-12-24-mixin-inheritance.md）
    def check_comparable
      above = %i[< <= > >= ==].flat_map { @owners[_1] || [] }
      return if above.empty?

      @nodes.of(Prism::ClassNode, Prism::ModuleNode).each do |c|
        next unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.body.is_a?(Prism::StatementsNode)
        next unless c.body.body.any? { |s| s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil? && s.arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::ConstantReadNode) && a.name == :Comparable } }

        related = related_names(c)
        raise GiveUp if above.any? { |o| !o.equal?(c) && (related.nil? || related.include?(owner_constant(o))) }
      end
    end

    # c のメソッド探索に出てきうるクラスとモジュールの名前（同じ名前を開き直したものも見る）。文面からわからなければ nil
    def related_names(c)
      mixes = @nodes.grep(Prism::CallNode).select { |n| %i[include prepend].include?(n.name) }
      return nil if mixes.any? { |n| n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
      return nil if @nodes.grep(Prism::SymbolNode).any? { |n| %w[include prepend].include?(n.unescaped) }
      return nil unless constant?(c.constant_path)

      names = [c.name]
      names.each do |name|
        return nil if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == name }

        @nodes.of(Prism::ClassNode, Prism::ModuleNode).each do |d|
          next unless (d.is_a?(Prism::ClassNode) || d.is_a?(Prism::ModuleNode)) && d.name == name

          inside = d.location.start_offset..d.location.end_offset
          found = mixes.select { |n| inside.cover?(n.location.start_offset) }.flat_map { |n| n.arguments&.arguments.to_a }
          found << d.superclass if d.is_a?(Prism::ClassNode) && d.superclass
          return nil unless found.all? { |a| constant?(a) }

          names.concat(found.map(&:name) - names)
        end
      end
      names
    end

    def constant?(n) = n.is_a?(Prism::ConstantReadNode)

    def number?(n) = n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::FloatNode)

    # 数のリテラルだけの計算か。文字列の `<=>` は相手の `<=>` を呼び、Object#<=> が `==` を呼ぶが、数の `<=>` は呼ばない
    def computed_number?(n)
      return computed_number?(n.body.body[0]) if n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1

      number?(n) || (n.is_a?(Prism::CallNode) && %i[+ - * **].include?(n.name) && n.arguments&.arguments&.size == 1 && computed_number?(n.receiver) && computed_number?(n.arguments.arguments[0]))
    end

    # `===` が `==` を呼ばない受け手とパターン（CasePass が書く形では、範囲と正規表現に括弧がつく）。文字列の範囲は、比べる相手の
    # `<=>` を呼び、Object#<=> が `==` を呼ぶ
    def fixed_pattern?(r)
      r = r.body.body[0] if r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      case r
      when Prism::RangeNode then [r.left, r.right].compact.all? { number?(_1) }
      when Prism::RegularExpressionNode then true
      else module_constant?(r)
      end
    end

    # Hash の値がありうるか
    def hashes?
      code.match?(/\b(?:Hash|to_h|group_by|tally|tally_by|named_captures|parse|load|ENV)\b/n) || @nodes.any? { |n| [Prism::HashNode, Prism::KeywordHashNode, Prism::KeywordRestParameterNode].any? { |c| n.is_a?(c) } }
    end

    # ライブラリの定義（harness/library_sources/）の中か。そこでの `==` などは、値の `==` を呼ばないことを書くときに確かめてある
    def library?(n)
      n = @parent[n] until n.nil? || ((n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && LibraryPass::CLASS_OF.value?(n.name))
      !n.nil?
    end

    LITERALS = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].freeze

    def literal?(n) = LITERALS.any? { n.is_a?(_1) }

    # `C`・`C::D` のうち、このファイルか組み込みのクラス・モジュール
    def module_constant?(n)
      return false unless n.is_a?(Prism::ConstantReadNode)

      CORE_NAMES.include?(n.name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == n.name } ||
        @nodes.grep(Prism::ConstantWriteNode).any? { |c| c.name == n.name && struct_block?(c.value) }
    end

    # Array か、Array を継承したクラスか、モジュールが、join を定義しているか
    def array_join?
      return @array_join unless @array_join.nil?

      arrays = [:Array]
      classes = @nodes.grep(Prism::ClassNode)
      classes.size.times { classes.each { |c| arrays |= [c.name] if c.superclass.is_a?(Prism::ConstantReadNode) && arrays.include?(c.superclass.name) } }
      @array_join = @nodes.grep(Prism::DefNode).any? do |d|
        d.name == :join && d.receiver.nil? && (c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)) && (c.is_a?(Prism::ModuleNode) || arrays.include?(c.name))
      end
    end

    # to_s を呼ぶところ
    def text_call(n)
      case n
      when Prism::EmbeddedVariableNode
        helper(:text, 0)
        @edits[n] = -> { "\#{#{PREFIX}text(#{n.variable.slice})}" }
      when Prism::EmbeddedStatementsNode
        body = n.statements&.body.to_a
        return if body.empty? || (body.size == 1 && literal?(body[0]))

        helper(:text, 0)
        one = body.size == 1 && !command?(body[0])
        @edits[n] = lambda do
          t = render(n.opening_loc.end_offset, n.closing_loc.start_offset, [n.statements])
          "\#{#{PREFIX}text(#{one ? t : "(#{t})"})}".b
        end
      when Prism::CallNode
        as = n.arguments&.arguments.to_a
        if %i[puts print].include?(n.name) && n.receiver.nil? && as.any? && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || heredocs_in?(a) }
          name = n.name == :puts ? :show : :text
          helper(name, 0)
          return print_each(n, as, name) if as.size > 1 && loud_to_s?

          as.each { |a| wrap(a) { |t| "#{PREFIX}#{name}(#{n.name == :puts ? one_text(t) : t})" } unless literal?(a) || (a.is_a?(Prism::CallNode) && a.name == :to_s) }
        elsif n.name == :String && n.receiver.nil? && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !literal?(as[0])
          helper(:text, 0)
          wrap(as[0]) { |t| "#{PREFIX}text(#{t})" }
        elsif n.name == :join && n.receiver && as.size <= 1 && n.block.nil? && !n.safe_navigation? && as.none?(Prism::SplatNode) && !heredocs_in?(n)
          # 補いの関数は、Array なら組み込みの join を呼ぶ
          raise GiveUp if array_join?

          # 自作の join には、書いた数の引数を渡す
          own = as.empty? && @nodes.grep(Prism::DefNode).any? { |d| d.name == :join }
          helper(own ? :join_all : :join, 0)
          @edits[n] = -> { own ? "#{PREFIX}join_all(#{text(n.receiver)})" : "#{PREFIX}join(#{[text(n.receiver), as[0] ? text(as[0]) : "nil"].join(", ")})" }
        elsif n.name == :* && n.receiver && as.size == 1 && [Prism::StringNode, Prism::InterpolatedStringNode].include?(as[0].class) && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && !command?(n.receiver)
          # `ary * "-"` は `ary.join("-")`
          raise GiveUp if array_join?

          helper(:join, 0)
          helper(:times_text, 0)
          @edits[n] = -> { "#{PREFIX}times_text(#{text(n.receiver)}, #{text(as[0])})" }
        elsif n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && n.block.expression.unescaped == "to_s"
          raise GiveUp if heredocs_in?(n)

          helper(:to_s, 0)
          t = temp
          @edits[n] = lambda do
            head = @src.byteslice(n.message_loc.start_offset, n.message_loc.length)
            "#{"#{text(n.receiver)}#{n.call_operator}" if n.receiver}#{head}#{"(#{list(n)})" if n.arguments} { |#{t}| #{PREFIX}to_s(#{t}) }"
          end
        elsif n.name == :to_s && as.empty? && n.block.nil? && !(n.receiver && (literal?(n.receiver) || module_constant?(n.receiver)))
          raise GiveUp if heredocs_in?(n)

          helper(:to_s, 0)
          @edits[n] = -> { "#{PREFIX}to_s(#{n.receiver ? text(n.receiver) : "self"})" }
        elsif n.name == :to_s && as.any? && @nodes.grep(Prism::DefNode).any? { |d| d.name == :to_s && d.parameters }
          plain_arguments(n)
          raise GiveUp if n.block

          helper(:to_s, as.size)
          @edits[n] = -> { "#{helper_name(:to_s, as.size)}(#{n.receiver ? text(n.receiver) : "self"}, #{list(n)})" }
        end
      end
    end

    # 出力や例外のある to_s があるときの `puts a, b`。引数を全部評価してから、1つずつ to_s を呼んで出力する
    def print_each(n, as, name)
      raise GiveUp if @edits[n]

      @edits[n] = lambda do
        ts = as.map { temp }
        shown = ts.zip(as).map { |t, a| literal?(a) ? t : "#{PREFIX}#{name}(#{n.name == :puts ? one_text(t) : t})" }
        "(#{[*ts.zip(as).map { |t, a| "#{t} = (#{text(a)})" }, *shown.map { |x| "#{n.name}(#{x})" }].join("; ")})"
      end
    end

    # 引数 a を、書き換えた後の文面を引数にした式で置き換える
    def wrap(a)
      before = @edits[a]
      @edits[a] = lambda do
        t = before ? instance_exec(&before) : inner(a)
        # `puts f x`・`puts not(x)` のように、括弧のない引数を持つもの
        yield(!before && (command?(a) || a.is_a?(Prism::AndNode) || a.is_a?(Prism::OrNode)) ? "(#{t})" : t)
      end
    end

    def call(n)
      return if @edits[n]
      return single_write(n) if INDEX_WRITES.any? { _1 === n } && of_single?(n)

      case n
      when Prism::CallNode
        return if n.receiver.nil?

        if module_constant?(n.receiver)
          own = @single[n.receiver.name] || []
          base = { :!= => :==, :!~ => :=~ }[n.name]
          if base && own.include?(base) && !own.include?(n.name)
            plain_arguments(n)
            raise GiveUp if n.arguments&.arguments.to_a.size != 1 || n.block

            return @edits[n] = -> { "(#{text(n.receiver)}.#{op_name(base)}(#{list(n)}) ? false : true)" }
          end
          return unless own.include?(n.name)

          plain_arguments(n)
          # `C[i] = v` の値は v
          if n.name == :[]= && n.call_operator_loc.nil?
            return @edits[n] = lambda do
              vs = n.arguments.arguments.map { [temp, text(_1)] }
              "(#{vs.map { |v, t| "#{v} = (#{t}); " }.join}#{text(n.receiver)}.#{op_name(:[]=)}(#{vs.map(&:first).join(", ")}); #{vs.last[0]})"
            end
          end
          @edits[n] = -> { "#{text(n.receiver)}.#{op_name(n.name)}(#{list(n)})#{" #{text(n.block)}" if n.block}" }
        elsif n.name == :!= && @owners.key?(:==) && !@owners.key?(:!=)
          equality(n, "!")
        elsif n.name == :!~ && @owners.key?(:=~)
          return if n.receiver.is_a?(Prism::RegularExpressionNode)

          plain_arguments(n)
          helper(:=~, 1)
          @edits[n] = -> { "!#{helper_name(:=~, 1)}(#{text(n.receiver)}, #{list(n)})" }
        elsif n.name == :== && @owners.key?(:==)
          equality(n, "")
        elsif search?(n) && @owners.key?(:==)
          # 自作の each を持つ受け手では、要素の `==` が見えないところで動く
          raise GiveUp if code.match?(/\bEnumerable\b/n) || own_search?(n.name)
          # `s.index(re)` は `$~` を置く。関数の中で呼ぶと、呼んだ側から見えない
          raise GiveUp if n.name == :index && !literal?(n.arguments.arguments[0]) && code.match?(/\$[~1-9&`'+]|\blast_match\b/n)

          helper(n.name, 1)
          @edits[n] = -> { "#{PREFIX}#{n.name}(#{[text(n.receiver), list(n)].join(", ")})" }
        elsif n.name == :sum && @owners.key?(:+)
          sum(n)
        elsif %i[include? member?].include?(n.name) && @owners.key?(:==)
          helper(:include, 1)
          plain_arguments(n)
          raise GiveUp unless n.arguments&.arguments&.size == 1
          # `__sr_include` は include? を呼ぶ。include? か member? の一方だけを定義したクラスでは、答えが違いうる
          raise GiveUp if n.name == :member? && @nodes.grep(Prism::DefNode).any? { |d| %i[include? member?].include?(d.name) && !@parent[@parent[d]].then { |c| c.is_a?(Prism::ClassNode) && c.name.end_with?("#{PREFIX}base") } }

          @edits[n] = -> { "#{PREFIX}include(#{[text(n.receiver), list(n)].join(", ")})" }
        elsif @owners.key?(n.name) && n.name != :to_s && (n.name == :=~ || !literal?(n.receiver)) && !n.receiver.is_a?(Prism::RegularExpressionNode)
          plain_arguments(n)
          raise GiveUp if n.block
          raise GiveUp if hides_last_match?(n)

          # `o.[]=(i, v)` と書いた呼び出しの値は、代入と違って、メソッドが返した値
          op = n.name == :[]= && n.call_operator_loc ? :aset_call : n.name
          helper(op, n.arguments&.arguments.to_a.size)
          @edits[n] = -> { "#{helper_name(op, n.arguments&.arguments.to_a.size)}(#{[text(n.receiver), *(list(n) if n.arguments)].join(", ")})" }
        end
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode
        return unless @owners.key?(n.binary_operator)

        helper(n.binary_operator, 1)
        @edits[n] = -> { "#{n.name} = #{helper_name(n.binary_operator, 1)}(#{n.name}, #{text(n.value)})" }
      when Prism::CallOperatorWriteNode
        return unless @owners.key?(n.binary_operator)
        # OperandPass が残すのは、受け手が2回読んでも同じもの
        raise GiveUp if n.safe_navigation? || n.receiver.nil?

        helper(n.binary_operator, 1)
        @edits[n] = -> { "#{text(n.receiver)}.#{n.read_name} = #{helper_name(n.binary_operator, 1)}(#{text(n.receiver)}.#{n.read_name}, #{text(n.value)})" }
      when Prism::IndexOperatorWriteNode
        return unless [n.binary_operator, :[], :[]=].any? { @owners.key?(_1) }
        as = n.arguments&.arguments.to_a
        raise GiveUp unless n.receiver && as.size == 1 && !n.safe_navigation? && n.block.nil?

        @edits[n] = lambda do
          r, i = text(n.receiver), text(as[0])
          read = apply(:[], [r, i]) { "#{r}[#{i}]" }
          value = apply(n.binary_operator, [read, text(n.value)]) { "#{read} #{n.binary_operator} (#{text(n.value)})" }
          apply(:[]=, [r, i, value]) { "#{r}[#{i}] = #{value}" }
        end
        helper(:[], 1) if @owners.key?(:[])
        helper(:[]=, 2) if @owners.key?(:[]=)
        helper(n.binary_operator, 1) if @owners.key?(n.binary_operator)
      when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode
        raise GiveUp if @owners.key?(:[]) || @owners.key?(:[]=)
      when Prism::ClassVariableOperatorWriteNode, Prism::ConstantOperatorWriteNode
        raise GiveUp if @owners.key?(n.binary_operator)
      end
    end

    def apply(op, args) = @owners.key?(op) ? "#{helper_name(op, args.size - 1)}(#{args.join(", ")})" : yield

    # `s[re]`・`s[re] = v` は `$~` を書く
    def hides_last_match?(n) = %i[[] []=].include?(n.name) && !n.arguments.nil? && last_match_beside?(n, n.arguments.arguments[0])

    def equality(n, bang)
      raise GiveUp if n.safe_navigation?
      # nil・true・文字列・Symbol の `==` は、右辺のメソッドを呼ばない。文字列は、右辺が to_str を持てば右辺の `==` に聞く
      return if literal?(n.receiver) && !(n.receiver.is_a?(Prism::StringNode) && text_like?) && !n.receiver.is_a?(Prism::IntegerNode) && !n.receiver.is_a?(Prism::FloatNode)

      plain_arguments(n)
      helper(:==, 1)
      @edits[n] = -> { "#{bang}#{helper_name(:==, 1)}(#{text(n.receiver)}, #{list(n)})" }
    end

    # to_str を定義するクラスがあるか
    def text_like? = @nodes.grep(Prism::DefNode).any? { |d| d.name == :to_str }

    # `xs.index(v)`・`xs.count(v)`
    def search?(n)
      n.is_a?(Prism::CallNode) && %i[index find_index count].include?(n.name) && n.receiver && n.block.nil? && !n.safe_navigation? && n.arguments&.arguments.to_a.size == 1 &&
        !n.arguments.arguments[0].is_a?(Prism::SplatNode) && !n.arguments.arguments[0].is_a?(Prism::KeywordHashNode) && !heredocs_in?(n)
    end

    # Array・Range・Hash を継承したか開いたクラスが、同じ名前のメソッドを自分で定義しているか
    def own_search?(name)
      @nodes.grep(Prism::DefNode).any? do |d|
        next false unless d.is_a?(Prism::DefNode) && d.name == name
        # モジュールの定義は、どのクラスに入るかがわからない
        next !@parent[@parent[d]].is_a?(Prism::ProgramNode) unless (c = owner_class(d))

        ([c.name] + ancestors_of(c)).intersect?(%i[Array Range Hash Object Kernel BasicObject])
      end
    end

    # Range や Hash の sum は、初めの値の -0.0 を 0.0 にする。Array#sum は、数が続くあいだは誤差を補いながら足し、数でない値が出たらその後を `+` で足す
    def sum(n)
      name = n.block ? :sum_by : :sum
      helper(name, 0)
      t = temp if n.block.is_a?(Prism::BlockArgumentNode)
      @edits[n] = lambda do
        block = t ? " { |#{t}| #{t}.#{n.block.expression.unescaped} }" : (" #{text(n.block)}" if n.block)
        "#{PREFIX}#{name}(#{text(n.receiver)}, #{n.arguments ? list(n) : "0"})#{block}"
      end
    end

    def plain_arguments(n)
      raise GiveUp if n.safe_navigation? || n.block.is_a?(Prism::BlockArgumentNode)
      raise GiveUp if n.arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      raise GiveUp if heredocs_in?(n)
    end

    def list(n) = n.arguments&.arguments.to_a.map { |a| argument_text(a) }.join(", ")

    # 引数の並びに書くと意味が変わる `a = b rescue c` などは括弧に入れる
    def argument_text(a)
      t = text(a)
      command?(a) ? "(#{t})" : t
    end

    def command?(a) = a.is_a?(Prism::CallNode) && a.arguments && a.opening_loc.nil? && a.name.match?(/\A[a-z_]/)

    def helper_name(op, size) = "#{PREFIX}#{NAMES.fetch(op, op)}#{size unless size == usual_size(op)}"

    # 演算子をふつうに書いたときの引数の数
    def usual_size(op) = { :[]= => 2, :+@ => 0, :-@ => 0, :~ => 0, :! => 0, :to_s => 0 }.fetch(op) { NAMES.key?(op) || SEARCHES.include?(op) ? 1 : 0 }

    def helper(op, size)
      @helpers[[op, size]] = true
      helper(:==, 1) if (SEARCHES.include?(op) || op == :!= && @owners.key?(:==)) && !@helpers[[:==, 1]]
      TEXTS[op]&.each { |need| helper(need, 0) }
      helper(:+, 1) if SUMS.include?(op)
    end

    # 先頭に、元の演算子を呼ぶだけの版を、クラスの定義の後ろに、それまでのクラスを見る版を置く
    def place_helpers
      @heads = []
      return if @helpers.empty?
      return place_once if defines_only?(owners_of_helpers.last)

      # クラスの本体の途中で動く呼び出しには、まだそのクラスを見る版がない
      raise GiveUp if @boxed && (hooks? || !@single.keys.all? { |c| quiet?(class_statement(c)) })

      after = {}.compare_by_identity
      @helpers.each_key do |op, size|
        text = helper_text(op, size, [])
        # 親が同じ演算子を持つクラスの値は、親を見れば呼べる
        owners = own_operators(op).sort_by { _1.location.start_offset }
        names = owners.map { owner_constant(_1) }
        owners.each_with_index do |o, i|
          seen = names.first(i + 1)
          new = helper_text(op, size, seen.uniq)
          (after[o] ||= []) << new unless new == text
          text = new
        end
      end
      # `require "stringio"` は、いちばん前になければ読めない
      top = @root.statements.body.drop_while { |s| s.is_a?(Prism::CallNode) && s.name == :require }
      head = @helpers.keys.map { |op, size| helper_text(op, size, []) }.join("; ")
      @heads = after.keys | [top[0]]
      @heads.each do |s|
        before = @edits[s]
        @edits[s] = lambda do
          body = before ? instance_exec(&before) : inner(s)
          "#{"#{head}; ".b if s.equal?(top[0])}#{body}#{"; #{after[s].join("; ")}".b if after[s]}".b
        end
      end
    end

    # 演算子を持つクラスの定義が全部すむまで何も動かなければ、関数はその後に1回だけ置く。同じ名前の def が2つあると、
    # 評価器では動くが、証明に使う Lean のコードにできない
    def place_once
      last = owners_of_helpers.last
      @heads = [last]
      before = @edits[last]
      defs = @helpers.keys.map { |op, size| helper_text(op, size, own_operators(op).map { owner_constant(_1) }.uniq) }.join("; ")
      @edits[last] = -> { "#{before ? instance_exec(&before) : inner(last)}; #{defs}".b }
    end

    def owners_of_helpers = @helpers.keys.flat_map { |op, _| own_operators(op) }.uniq(&:__id__).sort_by { _1.location.start_offset }

    # 親も names に入っているクラスを除く（親の値かを見れば足りる）
    def outermost_names(names)
      names.reject { |c| (ancestors_of(@nodes.grep(Prism::ClassNode).find { |n| n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == c }) & (names - [c])).any? }
    end

    def own_operators(op)
      return @owners[:[]=] if op == :aset_call
      return @owners[:==] if SEARCHES.include?(op)
      return @owners[:+] if SUMS.include?(op)
      return @owners.values.flatten.uniq(&:__id__) if op == :sent

      TEXTS.key?(op) ? @owners[:to_s] : @owners[op]
    end

    def owner_constant(o) = o.is_a?(Prism::ConstantWriteNode) ? o.name : o.constant_path.name

    # owners は、演算子を持つクラスの名前
    def helper_text(op, size, owners)
      return sent_text(owners) if op == :sent

      name = helper_name(op, size)
      op, called = :[]=, true if op == :aset_call
      kind = TEXTS.key?(op) ? :to_s : op
      classes = @boxed ? owners.select { |c| @single[c]&.include?(op) } : []
      owners = outermost_names(owners & (@objects[kind] || []))
      belongs = ->(v) { [*owners.map { |c| "#{v}.is_a?(#{c})" }, *classes.map { |c| "#{c}.equal?(#{v})" }].join(" || ") }
      mine = belongs.("r")
      case op
      when :include then return "def #{name}(r, a) = r.is_a?(Array) ? r.any? { |v| v.equal?(a) || #{helper_name(:==, 1)}(v, a) } : r.include?(a)"
      when :index then return "def #{name}(r, a) = r.is_a?(Array) ? r.index { |v| v.equal?(a) || #{helper_name(:==, 1)}(v, a) } : r.index(a)"
      when :find_index then return "def #{name}(r, a) = r.is_a?(Array) || r.is_a?(Range) || r.is_a?(Hash) ? r.find_index { |v| v.equal?(a) || #{helper_name(:==, 1)}(v, a) } : r.find_index(a)"
      when :count then return "def #{name}(r, a) = r.is_a?(Array) || r.is_a?(Range) || r.is_a?(Hash) ? r.count { |v| v.equal?(a) || #{helper_name(:==, 1)}(v, a) } : r.count(a)"
      when :join
        return "def #{name}(r, a) = r.is_a?(Array) ? r.map { |v| v.is_a?(Array) ? #{name}(v, a) : #{joined} }.join(a) : r.join(a)" unless joined.include?("out_of_model")

        return "def #{name}(r, a); return r.join(a) unless r.is_a?(Array); xs = r.map { |v| v.is_a?(Array) ? #{name}(v, a) : #{joined} }; a.nil? ? xs.join : xs.join(a); end"
      when :times_text then return "def #{name}(r, a) = r.is_a?(Array) ? #{helper_name(:join, 0)}(r, a) : r * a"
      when :join_all then return "def #{name}(r) = r.is_a?(Array) ? r.map { |v| v.is_a?(Array) ? #{name}(v) : #{joined} }.join : r.join"
      when :show then return "def #{name}(r) = r.is_a?(Array) ? r.map { |v| #{name}(v) } : #{PREFIX}text(r)"
      when :sum, :sum_by
        block = op == :sum_by
        core = "r.is_a?(Range) && r.begin.is_a?(Integer) && s.is_a?(Integer)"
        return "def #{name}(r, s); return #{PREFIX}out_of_model(\"sum of an object\") unless r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Range); #{"return r.sum(s) if #{core}; " unless block}" \
               "s += 0 if s.is_a?(Float) && !r.is_a?(Array); xs = []; n = s.is_a?(Numeric); r.each { |x| #{"x = yield(x); " if block}if n && x.is_a?(Numeric) then xs << x else (s = xs.sum(s) if n; n = false; s = #{helper_name(:+, 1)}(s, x)) end }; n ? xs.sum(s) : s; end"
      when :text
        return "def #{name}(r) = r" if owners.empty?

        return "def #{name}(r); return r unless #{mine}; s = r.#{op_name(:to_s)}; s.is_a?(String) ? s : #{PREFIX}out_of_model(\"a to_s that does not return a String\"); end"
      end

      args = %w[a b c d].first(size)
      call = mine.empty? ? "" : "#{mine} ? r.#{op_name(op)}#{"(#{args.join(", ")})" unless args.empty?} : "
      list = args.map { ", #{_1}" }.join
      return "def #{name}(r#{list}) = #{call}r.to_s(#{args.join(", ")})" if op == :to_s && size.positive?

      if size != usual_size(op) && !%i[[] []=].include?(op)
        return "def #{name}(r#{list}) = #{call}#{PREFIX}out_of_model(\"an operator with #{size} arguments\")"
      end

      case op
      # `"s" =~ obj` は `obj =~ "s"` を呼ぶ
      when :=~
        "def #{name}(r, a) = #{call}#{"r.is_a?(String) && (#{belongs.("a")}) ? a.#{op_name(op)}(r) : " unless mine.empty?}r =~ a"
      # Object#!= は、`==` の否定
      when :!= then "def #{name}(r, a) = #{call}#{@owners.key?(:==) ? "!#{helper_name(:==, 1)}(r, a)" : "r != a"}"
      when :== then "def #{name}(r, a) = #{call}#{equality_text(belongs.("a"))}r == a"
      when :[]= then "def #{name}(r#{list}); #{"return r.#{op_name(op)}(#{args.join(", ")}) if #{mine}; " if called && !mine.empty?}#{call}(r[#{args[0..-2].join(", ")}] = #{args.last}); #{args.last}; end"
      when :[] then "def #{name}(r#{list}) = #{call}r[#{args.join(", ")}]"
      when :to_s then "def #{name}(r) = #{call}r.to_s"
      else "def #{name}(r#{list}) = #{call}#{size.zero? ? "#{op.to_s[0]}r" : "r #{op} a"}"
      end
    end

    # join の中の、配列でない要素 v の文字列。to_s より先に to_str と to_ary を試す（ConvertPass・ToAryPass が名前を変えたもの）
    def joined
      names = @nodes.grep(Prism::DefNode).map(&:name).uniq & %I[#{PREFIX}to_str #{PREFIX}to_ary]
      return "#{PREFIX}text(v)" if names.empty?

      # クラスの名前は書かない。クラスを定義する前に呼ぶことがある
      "#{names.map { "v.respond_to?(:#{_1})" }.join(" || ")} ? #{PREFIX}out_of_model(\"join of an object with to_str or to_ary\") : #{PREFIX}text(v)"
    end

    # 数の `==` は、右辺が数でなければ右辺の `==` に聞く。文字列の `==` は、右辺が to_str を持つときだけ聞く。配列と Hash の `==` は、要素の `==` を呼ぶ
    def equality_text(theirs)
      return "" if theirs.empty?

      eq = helper_name(:==, 1)
      "#{text_like? ? "(r.is_a?(Numeric) || r.is_a?(String) && a.respond_to?(:to_str))" : "r.is_a?(Numeric)"} && (#{theirs}) ? (a.#{op_name(:==)}(r) ? true : false) : " \
        "r.is_a?(Array) && a.is_a?(Array) ? r.size == a.size && (0...r.size).all? { |i| r[i].equal?(a[i]) || #{eq}(r[i], a[i]) } : " \
        "r.is_a?(Hash) && a.is_a?(Hash) ? r.size == a.size && r.keys.all? { |k| a.key?(k) && (r.fetch(k).equal?(a.fetch(k)) || #{eq}(r.fetch(k), a.fetch(k))) } : "
    end
  end
end
