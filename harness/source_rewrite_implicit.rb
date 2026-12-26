# frozen_string_literal: true

require_relative "implicit_callers"

module SourceRewrite
  # 組み込みのクラスの `==` を定義し直したファイルの `a != b` を、`!(a == b)` にする（BasicObject#!= は `==` を呼んで、真偽を逆にする）
  class NotEqualPass < Pass
    private

    def plan
      return unless @nodes.grep(Prism::DefNode).any? { |n| n.name == :== && n.receiver.nil? && (c = owner_class(n)) && (CORE_NAMES.include?(c.name) || (c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.superclass.name))) }
      return if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && %i[!= !].include?(n.name)) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "!=") }

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :!= && n.receiver && n.arguments&.arguments&.size == 1 && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)

        # 引数が `*x` の形は、演算子では書けない
        @edits[n] = -> { "(!(#{text(n.receiver)} == #{text(n.arguments.arguments[0])}))" } if n.call_operator_loc.nil?
      end
    end
  end

  # 開いたクラスのメソッドを、このファイルが使う組み込みのメソッドや構文が中で呼びうるか（docs/decisions/2026-12-24-implicit-callers.md）。
  #
  # 中で呼ぶものがなければ、`Integer#to_s` や `Array#each` の定義し直しも、文面に書いた呼び出しからしか呼ばれないので、CorePass が関数にできる。
  # 何が何を呼ぶかは、CRuby で実測した表 IMPLICIT_CALLERS（harness/implicit_callers.rb）で見る。
  module ImplicitCalls
    # 表に入れず、いつも断る名前
    ALWAYS = %i[initialize initialize_copy initialize_dup initialize_clone allocate new inherited included class respond_to? instance_of? exception backtrace set_backtrace
                full_message detailed_message to_str to_int to_open to_json to_yaml pretty_print pretty_print_cycle marshal_dump marshal_load _dump __id__ instance_variables
                call name cause].freeze

    # その値が関わるときだけ呼ぶ操作（表の `op@Time`）について、その値がこのファイルにありうるか
    RARE = {
      "Rational" => /\b(?:Rational|to_r|rationalize|quo|Time)\b|\d+r\b|\*\*|\bpow\b/n,
      "Complex" => /\b(?:Complex|to_c|polar|rect|rectangular|i)\b|\di\b|\*\*|\bpow\b/n,
      "Time" => /\b(?:Time|File|Process)\b/n,
      "Set" => /\b(?:Set|SortedSet|to_set)\b/n,
      "Enumerator" => /\b(?:Enumerator|to_enum|enum_for|lazy|each_entry|loop|step|chunk|chunk_while|slice_when|slice_before|slice_after)\b/n
    }.freeze
    # ブロックなしで呼ぶと Enumerator を返すもの
    ENUMERATORS = %i[each each_with_index each_index each_slice each_cons each_with_object each_char each_byte each_line each_key each_value each_pair each_codepoint
                     each_grapheme_cluster reverse_each times upto downto step cycle map map! collect collect! flat_map collect_concat select select! filter filter!
                     reject reject! filter_map partition group_by sort_by sort_by! min_by max_by minmax_by find detect find_index find_all delete_if keep_if
                     take_while drop_while gsub gsub! permutation combination transform_values transform_keys].freeze

    # 構文の印と、それにあたるノード
    TOKENS = {
      "%interp" => [Prism::EmbeddedStatementsNode, Prism::EmbeddedVariableNode],
      "%splat" => [Prism::SplatNode],
      "%dsplat" => [Prism::AssocSplatNode],
      "%masgn" => [Prism::MultiWriteNode, Prism::MultiTargetNode],
      "%block_arg" => [Prism::BlockArgumentNode],
      "%for" => [Prism::ForNode],
      "%hash" => [Prism::HashNode],
      "%rescue" => [Prism::RescueNode, Prism::RescueModifierNode],
      "%in" => [Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode],
      "%case" => [Prism::CaseNode, Prism::RescueNode],
      "%range" => [Prism::RangeNode, Prism::FlipFlopNode]
    }.freeze
    # ノードで見分けない印（表に出たら、いつもあるとみなす）
    EVERYWHERE = %w[%not %safe %defined %yield].freeze

    # 中で呼ぶ操作のうち、呼び出しを文面に書き出せるもの（text_call・proc_call）
    SPELLED = { to_s: %w[%interp puts print join * String to_s], to_proc: %w[%block_arg], :== => %w[==], :<=> => %w[<=>] }.freeze

    private

    # クラス k で定義し直した name を、書き出せない形で、組み込みが中で呼びうるか
    def called_inside?(k, name)
      return true if ALWAYS.include?(name)
      # Numeric を継承したクラスの値などは、実測していない。組み込みにない名前なら、どの値でも中では呼ばれない
      return true if (IMPLICIT_CALLERS.key?(name.to_s) || BUILTIN[name] || CoreFacts::UNWRITTEN.include?(name)) && !GENERAL_MODULES.include?(k) && bases.any? { |b| b <= k }

      (IMPLICIT_CALLERS[name.to_s] || {}).any? do |classes, ops|
        classes.split.any? { |c| reaches_value?(k, Object.const_get(c), name) } && ops.split.any? { |op| used_operation?(op) && !spelled?(name, op) && !(%i[== <=>].include?(name) && apart?(name, op)) }
      end
    end

    def spelled?(name, op)
      return false unless SPELLED.fetch(name, []).include?(op)
      return @nodes.none? { |n| called_names(n).include?(:*) && !product?(n) } if op == "*"
      # 文面の `x.to_s` の先で、組み込みの to_s が中身の to_s を呼ぶのは、Range の両端と、文字列でない値で作った例外
      return !inner_text? if op == "to_s"

      @spelled = true
    end

    # 要素の `==`・`<=>` を呼びうる操作 op が、このファイルでは、数か、このファイルのクラスにだけ使われているか
    def apart?(name, op)
      return false unless [*%w[- % & | < <= > >= new], *(%w[[] ==] if name == :<=>)].include?(op) && @nodes.none? { |n| n.class.name.match?(/OperatorWriteNode/) || (n.is_a?(Prism::SymbolNode) && n.unescaped == op) }

      calls = @nodes.grep(Prism::CallNode).select { |n| n.name.to_s == op }
      # 書式にする文字列がない
      return true if op == "%" && @nodes.grep(Prism::StringNode).none? { |n| n.unescaped.b.include?("%") }
      # 添字の Range は、両端を比べる
      return calls.all? { |n| (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::IntegerNode) || a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) } } if op == "[]"
      # `<=>` を呼ぶのは Range.new だけ
      return calls.all? { |n| n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name != :Range } if op == "new" && name == :<=>
      return calls.all? { |n| n.receiver.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.receiver.name) && @nodes.grep(Prism::ClassNode).any? { |c| c.name == n.receiver.name } } if op == "new"

      calls.all? { |n| number?(n.receiver) && (!op.match?(/[<>=]/) || number?(n.arguments&.arguments&.first)) }
    end

    def number?(n)
      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && number?(n.body.body.last)
      when Prism::IntegerNode, Prism::FloatNode then true
      when Prism::SelfNode then %i[Integer Float].include?(enclosing(n, Prism::ClassNode)&.name)
      when Prism::CallNode then (%i[+ - * / % abs -@].include?(n.name) && number?(n.receiver)) || (%i[size length].include?(n.name) && n.receiver && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name })
      end
    end

    # Range か例外の値がありうるか
    def inner_text? = operations.key?("%range") || operations.key?("%rescue") || code.match?(/\b(?:Range|Exception|\w*Error)\b/n)

    # `*` のうち、配列を join する形（`[1, 2] * ","`）でないとわかるもの
    def product?(n)
      n.is_a?(Prism::CallNode) && (text_literal?(n.receiver) || [n.receiver, n.arguments&.arguments&.first].any? { |x| x.is_a?(Prism::IntegerNode) || x.is_a?(Prism::FloatNode) })
    end

    # to_s・to_proc を中で呼ぶ操作に、足したメソッドの呼び出しを書き出す
    def spell_calls
      return unless @spelled

      SPELLED.each_key do |name|
        ms = @groups[name] or next
        # 定義がそろう前に動く操作は、どの定義を呼ぶかを追わない
        raise GiveUp unless sub_only?(name) || loud_before(ms.map { top_index(_1.open) }.max).empty?

        next equal_calls if name == :==
        next compare_calls if name == :<=>

        @nodes.each { |n| name == :to_s ? text_call(n) : proc_call(n) }
      end
    end

    # 文面の `a == b` は、呼び分ける関数が、足した定義か __sr_core_equal を呼ぶ。`!=` は NotEqualPass が `!(a == b)` にした
    def equal_calls
      raise GiveUp if @stage.keys.any? { |n| n.is_a?(Prism::CallNode) && n.name == :== } || code.match?(/\b(?:Struct|Data|Set|to_str)\b|\bdef !/n)
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :!= }
    end

    # 文面の `a <=> b` は、呼び分ける関数が、足した定義か __sr_core_compare を呼ぶ
    def compare_calls
      raise GiveUp if @stage.keys.any? { |n| n.is_a?(Prism::CallNode) && n.name == :<=> } || code.match?(/\b(?:Struct|Data|Set|Time|to_str|to_ary|def\s+coerce)\b/n)
    end

    # 文字列にするところ。String はそのまま使い、to_s を呼ばない
    def text_call(n)
      case n
      when Prism::EmbeddedVariableNode
        spell(n) { "\#{#{wrap(:text, n.variable.slice)}}" }
      when Prism::EmbeddedStatementsNode
        return if n.statements.nil? || text_literal?(n.statements.body.last)

        spell(n) { "\#{#{wrap(:text, "(#{text(n.statements)})")}}" }
      when Prism::CallNode
        as = n.arguments&.arguments || []
        return if as.all? { text_literal?(_1) } && n.name != :join

        case n.name
        when :puts, :print, :String
          return if n.name == :String && n.receiver
          raise GiveUp unless n.receiver.nil? && n.block.nil? && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

          raise GiveUp if as.size > 1 && loud_to_s?
          kind = n.name == :puts ? :show : :text
          return spell(n) { wrap(:text, argument_text(as[0])) } if n.name == :String

          spell(n) { "#{n.name}(#{as.map { |a| text_literal?(a) ? argument_text(a) : wrap(kind, n.name == :puts ? one_text(argument_text(a)) : argument_text(a)) }.join(", ")})" }
        when :join
          raise GiveUp unless n.receiver && n.block.nil? && !n.safe_navigation? && as.size <= 1 && as.none?(Prism::SplatNode)

          spell(n) { "#{wrap(:show, text(n.receiver))}.join(#{as.map { argument_text(_1) }.join})" }
        end
      end
    end

    # `&x` に渡す値。nil はブロックなし、Proc と Symbol は組み込みのまま
    def proc_call(n)
      return unless n.is_a?(Prism::BlockArgumentNode) && n.expression && !block_parameter?(n)

      if n.expression.is_a?(Prism::SymbolNode)
        # `&:m` は、ほかの書き換えがブロックに直す。Symbol の to_proc を定義し直したときは、その定義を呼ぶので直せない
        raise GiveUp if covers?(:to_proc, Symbol)

        return
      end

      spell(n) { "&#{wrap(:proc, "(#{text(n.expression)})")}" }
    end

    def text_literal?(n) = n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode)

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n) || in_heredoc?(n)

      @edits[n] = body
    end

    def in_heredoc?(n)
      n = @parent[n] until n.nil? || heredoc?(n)
      !n.nil?
    end

    def wrap(kind, value)
      "#{PREFIX}core_#{kind}(#{value})"
    end

    # spell_calls の文面が呼ぶ関数
    def spelled_helpers
      return {} unless @spelled || (@groups.key?(:dig) && @subs.any?)

      out = {}
      if @groups.key?(:to_s)
        range = "r.is_a?(Range) ? #{PREFIX}core_text(r.begin) + (r.exclude_end? ? \"...\" : \"..\") + #{PREFIX}core_text(r.end) : " if inner_text? && !covers?(:to_s, Range)
        error = "r.is_a?(Exception) ? #{PREFIX}out_of_model(\"to_s of an exception\") : " if inner_text?
        out[:to_s] = "def #{PREFIX}core_str(t) = t.is_a?(String) ? t : #{PREFIX}out_of_model(\"to_s that does not return a String\"); " \
                     "def #{PREFIX}core_text(r) = r.is_a?(String) ? r : #{range}#{error}#{PREFIX}core_str(#{helper(:to_s, 0, nil)}(r)); " \
                     "def #{PREFIX}core_show(r) = r.is_a?(Array) ? r.map { |v| #{PREFIX}core_show(v) } : #{PREFIX}core_text(r)"
      end
      if @groups.key?(:==)
        # 組み込みの `==`。配列などは要素の `==` を呼ぶ。数と数でない値の比較は、右辺の `==` を呼ぶ
        # 継承したクラスだけが `==` を定義するなら、配列どうしは要素を前から比べられる
        rows = @groups[:==].all? { |m| @subs.key?(m.klass) }
        fn = helper(:==, 1, nil)
        array = "r.is_a?(Array) && x.is_a?(Array) ? #{PREFIX}core_same(r, x) : r.is_a?(Hash) && x.is_a?(Hash) ? r.equal?(x) || (r.size == x.size && (r.empty? || r.compare_by_identity? == x.compare_by_identity?) && r.all? { |k, v| x.key?(k) && (v.equal?(x[k]) || #{fn}(v, x[k])) }) : " if rows
        out[:==] = "#{"def #{PREFIX}core_same(r, x); return true if r.equal?(x); return false if r.size != x.size; i = 0; while i < r.size; return false unless r[i].equal?(x[i]) || #{fn}(r[i], x[i]); i += 1; end; true; end; " if rows}def #{PREFIX}core_equal(r, x) = #{array}r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Range) || r.is_a?(Exception) ? " \
                   "#{PREFIX}out_of_model(\"== of a value that compares its parts\") : " \
                   "(r.is_a?(Integer) || r.is_a?(Float)) && !x.is_a?(Integer) && !x.is_a?(Float) ? (#{helper(:==, 1, nil)}(x, r) ? true : false) : r == x"
      end
      if @groups.key?(:<=>)
        # 組み込みの `<=>`。文字列は、文字列でない右辺の `<=>` を呼んで符号を逆にする。配列は要素の `<=>` を前から呼ぶ
        out[:<=>] = "def #{PREFIX}core_turn(c) = c.nil? ? nil : c > 0 ? -1 : c < 0 ? 1 : 0; " \
                    "def #{PREFIX}core_rows(r, x); return 0 if r.equal?(x); i = 0; while i < r.size && i < x.size; c = #{helper(:<=>, 1, nil)}(r[i], x[i]); return c unless c.is_a?(Integer) && c == 0; i += 1; end; r.size <=> x.size; end; " \
                    "def #{PREFIX}core_compare(r, x) = r.is_a?(String) ? (x.is_a?(String) ? r <=> x : #{PREFIX}core_turn(#{helper(:<=>, 1, nil)}(x, r))) : " \
                    "r.is_a?(Array) ? (x.is_a?(Array) ? #{PREFIX}core_rows(r, x) : nil) : " \
                    "r.is_a?(Integer) || r.is_a?(Float) ? (x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) ? r <=> x : nil) : " \
                    "r.is_a?(Symbol) ? (x.is_a?(Symbol) ? r <=> x : nil) : r <=> x"
      end
      if @groups.key?(:dig) && @subs.any?
        out[:dig] = "def #{PREFIX}core_dig(r, k, *ks); v = r.is_a?(Array) || r.is_a?(Hash) ? r[k] : (return r.dig(k, *ks)); ks.empty? || v.nil? ? v : #{helper_dig}; end"
      end
      if @groups.key?(:to_proc)
        others = [TrueClass, FalseClass, Integer, Float, String, Array, Range].reject { covers?(:to_proc, _1) }
        error = "(#{others.map { "r.is_a?(#{_1})" }.join(" || ")}) ? raise(TypeError, \"no implicit conversion of \#{r.class} into Proc\") : " unless others.empty?
        out[:to_proc] = "def #{PREFIX}core_block(b) = b.is_a?(Proc) ? b : #{PREFIX}out_of_model(\"to_proc that does not return a Proc\"); " \
                        "def #{PREFIX}core_proc(r) = r.nil? ? nil : #{error}#{PREFIX}core_block(#{helper(:to_proc, 0, nil)}(r))"
      end
      out
    end

    # 中の値の dig。持たない値は TypeError
    def helper_dig
      none = "v.is_a?(Integer) || v.is_a?(String) || v.is_a?(Symbol) || v.is_a?(Float) || v == true || v == false ? raise(TypeError, \"\#{v.class} does not have #dig method\") : #{PREFIX}core_dig(v, *ks)"
      "(#{branches(:dig, "v") { |m| m ? invoke(m, "v", "*ks") : "(#{none})" }})"
    end

    # 足した name が、クラス c の値に届くか
    def covers?(name, c) = @groups[name].any? { |m| c <= core(m.klass) }

    # クラス c の値の name の呼び出しが、k で定義し直したものに届くか
    def reaches_value?(k, c, name)
      # 実測の Object は、このファイルのクラスの値も代表する
      return GENERAL_MODULES.any? { k.equal?(_1) } || k == Object if c == Object
      return k <= c unless c <= k

      # c の側に、もっと近い定義がある
      !(c.method_defined?(name) && (owner = c.instance_method(name).owner) != k && owner <= k && !@opens.any? { |o| core(o.name).equal?(owner) })
    end

    GENERAL_MODULES = [Object, Kernel, Comparable, Enumerable].freeze

    def used_operation?(op)
      op, rare = $~[1], $~[2] if op.match(/\A(.+)@([A-Z]\w+)\z/)
      return false if rare && !rare_value?(rare)

      operations.include?(op)
    end

    def rare_value?(name)
      (@rare_values ||= {}).fetch(name) do
        @rare_values[name] = code.match?(RARE.fetch(name)) || (name == "Enumerator" && @nodes.grep(Prism::CallNode).any? { |n| enumerator?(n) })
      end
    end

    # Enumerator を返しうる呼び出しか。`(1..5) % 2` は step と同じ
    def enumerator?(n)
      n.is_a?(Prism::CallNode) && n.block.nil? && n.receiver && (ENUMERATORS.include?(n.name) || (n.name == :% && !text_literal?(n.receiver) && code.match?(/\.\.|\bRange\b/n)))
    end

    # このファイルが使う、メソッドの名前と構文の印
    def operations
      @operations ||= begin
        any_name = @nodes.grep(Prism::CallNode).any? { |n| CoreFacts::NAMED.include?(n.name) && n.arguments && !name_literal?(n.arguments.arguments[0]) }
        out = EVERYWHERE.dup
        @nodes.each do |n|
          out.concat((any_name ? mentioned_names(n) : called_names(n)).map(&:to_s))
          TOKENS.each { |t, kinds| out << t if kinds.any? { |k| n.is_a?(k) } }
          out << "%params" if (n.is_a?(Prism::BlockParametersNode) || n.is_a?(Prism::NumberedParametersNode)) && spread?(n)
          out << enclosing(n, Prism::DefNode)&.name.to_s if n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)
        end
        out.to_h { [_1, true] }
      end
    end

    # 渡された1つの値を、配列として分けうるブロックの引数か
    def spread?(n)
      return n.maximum > 1 if n.is_a?(Prism::NumberedParametersNode)

      ps = n.parameters or return false
      ps.requireds.size + ps.optionals.size + ps.posts.size + (ps.rest ? 1 : 0) > 1 || (ps.requireds + ps.posts).any?(Prism::MultiTargetNode)
    end
  end
end
