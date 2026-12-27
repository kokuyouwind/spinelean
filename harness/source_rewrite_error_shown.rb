# frozen_string_literal: true

require_relative "source_rewrite_core_traps"

module SourceRewrite
  # 本体のある例外クラス（ErrorPass）のうち、組み込みの操作が中で呼ぶ定義（docs/decisions/2026-12-27-core-inheritance.md）。ErrorPass の一部で、
  # そのメソッドを使う。
  #
  # 自作の `to_s` は、CRuby と同じに呼ばれるたびに計算するように、呼ぶところを文面に書き出す。
  #
  #   "#{e}"・puts e      "#{__sr_error_str(e)}"
  #   p e・e.inspect      puts __sr_error_inspect(e)
  #   [e].join            __sr_error_trap([e]).join   （中に本体のある例外があれば、意味論の対象外で止まる）
  module ErrorShown
    include Changing

    # 組み込みの操作が中で呼びうるので、呼び出しを書き出すか止める、ふつうの名前
    IMPLICIT = %i[== <=> < > <= >= to_a].freeze
    # 表（implicit_callers.rb）は例外の行にこれを数えていない（sprintf は format の行にある）
    JOINS = %w[join * to_s pp warn sprintf].freeze
    SHOWS = %i[to_s message inspect].freeze

    private

    # 自作の to_s を呼ぶところを、書き出せるファイルか
    def loose_text
      raise GiveUp if code.match?(/\b(?:Set|OpenStruct|Data)\b|\bdef (?:self\.)?(?:inspect|puts|print|p)\b/n)

      @loose = @bodies.keys.select { |k| overrides?(k) }
      # 中身のクラスの to_s の名前を変えるので、名前で呼ぶものは読まない
      @methods[:message] |= @methods[:to_s]
    end

    def loose_type(v)
      ks = @loose.reject { |k| @loose.include?(@bodies[k].superclass.name) }
      ks.map { |k| "#{v}.is_a?(#{k})" }.join(" || ")
    end

    OWN_TEXT = "#{PREFIX}error_own_to_s".freeze

    # クラスの本体の中の `to_s` の名前を変える
    def loose_names(c)
      descendants(c).each do |n|
        case n
        when Prism::DefNode
          next unless n.name == :to_s && n.receiver.nil?

          raise GiveUp if @edits[n]
          at = n.name_loc.end_offset
          @edits[n] = -> { "def #{OWN_TEXT}".b + render(at, n.location.end_offset, n.compact_child_nodes) }
        when Prism::AliasMethodNode
          [n.new_name, n.old_name].each { |x| @edits[x] = -> { OWN_TEXT.b } if x.is_a?(Prism::SymbolNode) && x.unescaped == "to_s" }
        when Prism::CallNode
          if n.receiver.nil? && %i[alias_method attr_reader].include?(n.name)
            (n.arguments&.arguments || []).each { |x| @edits[x] = -> { ":#{OWN_TEXT}".b } if x.is_a?(Prism::SymbolNode) && x.unescaped == "to_s" }
          elsif n.name == :to_s && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && inside(n) == :object
            raise GiveUp if n.arguments || n.safe_navigation?

            @edits[n] = -> { "#{OWN_TEXT}".b }
          end
        end
      end
    end

    # --- 値を文字列にするところ ---

    def shown_places
      @nodes.each do |n|
        case n
        when Prism::EmbeddedVariableNode then raise GiveUp
        when Prism::EmbeddedStatementsNode
          last = n.statements&.body&.last or next
          need_around(last, :str) unless plain_text?(last)
        when Prism::CallNode then shown_call(n)
        when Prism::SymbolNode
          next unless %w[to_s inspect puts p print].include?(n.unescaped) && inside(n) != :body

          up = @parent[n]
          raise GiveUp if up.is_a?(Prism::ArgumentsNode) && ErrorMakers::CLASS_TAKERS.include?(@parent[up].then { _1.is_a?(Prism::CallNode) && _1.name })
          next unless up.is_a?(Prism::BlockArgumentNode)
          raise GiveUp unless %w[to_s inspect].include?(n.unescaped)

          t = temp
          name = n.unescaped == "to_s" ? :to_text : :inspect
          f = need(name)
          block_text(up, "{ |#{t}| #{f}(#{t}) }")
        end
      end
      need(:trap)
      ops = shown_operations
      trap_operations(ops, :trap)
      hidden_shows
      raise GiveUp if called_by_name?(SUBSTITUTES)
    end

    # 表にない、値の to_s や inspect が文面に入るところ。はじめの3つは、失敗したときの例外の文面
    def hidden_shows
      @nodes.each do |n|
        case n
        when Prism::MatchRequiredNode then trapped(n.value, :trap)
        when Prism::CaseMatchNode then trapped(n.predicate, :trap) unless n.else_clause
        when Prism::CallNode
          n.arguments&.arguments&.each { |x| trapped(x, :trap) } if n.name == :throw || SUBSTITUTES.include?(n.name)
          substituted(n) if n.block && SUBSTITUTES.include?(n.name)
        end
      end
      # 凍結した配列などに書き込むと、FrozenError の文面に中身が入る
      raise GiveUp if frozen_values? && container_written?
    end

    # 凍結した配列・Hash・Struct なら FrozenError になる書き込みがあるか
    def container_written?
      @nodes.any? do |n|
        next true if n.class.name.match?(/::(?:Index|Call)\w*(?:Write|Target)Node\z/)

        name = n.is_a?(Prism::CallNode) ? n.name : n.is_a?(Prism::SymbolNode) ? n.unescaped.b.to_sym : next
        CHANGES.include?(name) || WRITTEN.include?(name) || name.match?(/[!=]\z/n) && !%i[== != === <= >=].include?(name)
      end
    end

    WRITTEN = %i[pop shift delete delete_at delete_if keep_if rehash compare_by_identity instance_variable_set].freeze

    # 渡した Hash の値や、ブロックの値を文字列にするメソッド
    SUBSTITUTES = %i[sub sub! gsub gsub!].freeze

    def substituted(n)
      return if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode)
      raise GiveUp if n.block.is_a?(Prism::BlockArgumentNode) || !n.block.body.is_a?(Prism::StatementsNode) || descendants(n.block).any?(Prism::NextNode)

      trapped(n.block.body.body.last, :trap)
    end

    # 文字列か数とわかる値
    def plain_text?(n)
      return false if n.is_a?(Prism::SelfNode)
      return true if fixed_value?(n) || n.is_a?(Prism::InterpolatedStringNode)

      n.is_a?(Prism::CallNode) && !n.receiver.nil? && TEXT_CALLS.include?(n.name) && !named?(n.name)
    end

    TEXT_CALLS = %i[size length count class name bytesize].freeze

    # ファイルが、このメソッドを自分で定義しうるか
    def named?(name)
      (@named ||= [@nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::StringNode).map { |x| x.is_a?(Prism::DefNode) ? x.name : x.unescaped.to_sym }, code.match?(/\bmethod_missing\b/n)]).then { |names, any| any || names.include?(name) }
    end

    def shown_call(n)
      as = n.arguments&.arguments || []
      own = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      # 中身のオブジェクトの inspect は、例外の文面を使わない
      raise GiveUp if own && n.name == :inspect && inside(n)
      if %i[to_s inspect].include?(n.name) && !own
        return if plain_text?(n.receiver) || n.receiver.is_a?(Prism::ConstantReadNode) && !value_constant?(n.receiver)
        raise GiveUp if as.any? && !fixed?(n.receiver) && as.none?(Prism::IntegerNode) || n.safe_navigation? || n.block || heredocs_in?(n)
        return if as.any?

        name = need(n.name == :to_s ? :to_text : :inspect)
        @late << [n, -> { "#{name}(#{text(n.receiver)})".b }]
      elsif n.receiver.nil? && %i[puts print].include?(n.name)
        raise GiveUp if n.block
        return shown_in_order(n, as) if as.size > 1 && !as.all? { |x| plain_text?(x) }

        as.each do |x|
          next if plain_text?(x)
          raise GiveUp if x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(x)

          need_around(x, :str)
        end
      elsif written_to?(n)
        [*(n.receiver if n.name == :display), *as].each { |x| trapped(x, :trap) }
      elsif n.receiver.nil? && n.name == :p
        return if as.all? { |x| plain_text?(x) }
        raise GiveUp if n.block || heredocs_in?(n) || as.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) }

        name = need(:p)
        @late << [n, -> { (as.size == 1 ? "#{name}(#{text(as[0])})" : "[#{as.map { text(_1) }.join(", ")}].each { |v| #{name}(v) }").b }]
      end
    end

    # `puts a, b` は、引数を全部求めてから、1つずつ to_s を呼んで書く
    def shown_in_order(n, as)
      raise GiveUp if heredocs_in?(n) || as.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) }

      name = need(:str)
      v = temp
      @late << [n, -> { "([#{as.map { text(_1) }.join(", ")}].each { |#{v}| #{n.name}(#{name}(#{v})) }; nil)".b }]
    end

    # `$stdout.puts e` など、出力の相手を書いた呼び出し
    def written_to?(n)
      raise GiveUp if n.receiver.is_a?(Prism::SelfNode) && (WRITERS.include?(n.name) || n.name == :p)
      return false if n.receiver.nil? || %w[$stderr STDERR].include?(n.receiver.slice) && !code.match?(/\$stderr\s*=/n)

      WRITERS.include?(n.name) || n.name == :<< && (n.receiver.is_a?(Prism::GlobalVariableReadNode) || n.receiver.is_a?(Prism::ConstantReadNode) || code.match?(/\b(?:StringIO|IO|File|Tempfile)\b|\$stdout\s*[^.\s]/n))
    end

    WRITERS = %i[puts print write printf display].freeze

    # to_s・inspect・message を中で呼ぶ、上で書き出さない操作
    def shown_operations
      (table_operations(SHOWS) + JOINS - %w[%interp to_s inspect message puts print p detailed_message respond_to? new]).uniq
    end

    # 例外の names を中で呼ぶ操作の名前（表にあるもの）
    def table_operations(names)
      names.flat_map { |m| (IMPLICIT_CALLERS[m.to_s] || {}).flat_map { |ks, ops| ks.split.intersect?(%w[Exception Object]) ? ops.split.reject { _1.include?("@") && !_1.start_with?("@") } : [] } }.uniq
    end

    # 操作 ops の受け手・引数・値を書く所に、止まる印をつける
    def trap_operations(ops, fn)
      places, calls = ops.partition { CoreTraps::PLACES.key?(_1) }
      calls = calls.map(&:to_sym)
      raise GiveUp if called_by_name?(calls)

      changing = @nodes.grep(Prism::DefNode).select { |d| descendants(d).any? { |x| changes?(x, []) } }.map(&:name)
      @nodes.each do |n|
        places.each { |op| CoreTraps::PLACES[op].(n).each { |x| x.nil? ? (raise GiveUp unless op == "%hash") : trapped(x, fn) } }
        case n
        when Prism::CallNode
          next unless calls.include?(n.name)
          next if n.receiver.nil? && !Object.private_method_defined?(n.name)

          as = n.arguments&.arguments || []
          # 引数を求める間に、もう調べた値の中身が変わりうる
          raise GiveUp if (n.receiver ? as : as.drop(1)).any? { |a| [a, *descendants(a)].any? { |x| changes?(x, changing) } } && !(as.size == 1 && fixed_value?(n.receiver))

          [n.receiver, *as].compact.each { |x| trapped(x, fn) }
          raise GiveUp if n.block.is_a?(Prism::BlockNode) && CoreTraps::KEYED_BLOCKS.include?(n.name.to_s) || n.block.is_a?(Prism::BlockArgumentNode)
        when Prism::IndexOperatorWriteNode, Prism::CallOperatorWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode
          raise GiveUp if calls.include?(n.binary_operator) && !fixed?(n.value)
        end
      end
    end

    # `&:join` や `public_send(:join)` のように、names のどれかを Symbol や文字列で呼ぶか
    def called_by_name?(names)
      @nodes.of(Prism::SymbolNode, Prism::StringNode).any? do |n|
        next false unless n.unescaped.valid_encoding? && !n.unescaped.empty? && names.include?(n.unescaped.to_sym)

        up = @parent[n]
        up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::ArgumentsNode) && (ErrorMakers::CLASS_TAKERS + %i[inject reduce to_proc instance_method] - %i[raise fail]).include?(@parent[up].then { _1.is_a?(Prism::CallNode) && _1.name })
      end
    end

    def trapped(x, fn)
      x = x.expression || raise(GiveUp) if x.is_a?(Prism::SplatNode)
      return if fixed_value?(x) && !(x.is_a?(Prism::SelfNode) && inside(x)) || x.is_a?(Prism::InterpolatedStringNode) || x.is_a?(Prism::ConstantReadNode) && !value_constant?(x) || x.is_a?(Prism::RangeNode)
      raise GiveUp if x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) || x.is_a?(Prism::BlockArgumentNode) || heredocs_in?(x) || in_heredoc?(x)

      need_around(x, fn)
    end

    # x の値を、ほかの書き換えの後に、足す関数 fn に通す
    def need_around(x, fn)
      name = need(fn)
      @late << [x, nil, ->(t) { "#{name}(#{t})" }]
    end

    # 呼び出しごと置き換えるもの。受け手を包む前に使う
    def replace_late
      @late.each do |n, edit,|
        next unless edit
        raise GiveUp if @edits[n]

        @edits[n] = edit
      end
    end

    def wrap_late
      @late.each do |n, edit, block|
        next if edit

        was = @edits[n]
        @edits[n] = -> { block.call(was ? instance_exec(&was) : inner(n)).b }
      end
    end

    # 呼び出しの `&:m` を、ブロック text に替える
    def block_text(arg, text)
      call = @parent[arg]
      return @edits[arg] = -> { text.b } unless paren_args?(call)
      raise GiveUp if call.arguments

      from = call.opening_loc.start_offset
      @edits[call] = -> { render(call.location.start_offset, from, [call.receiver].compact) + " #{text}".b }
    end

    # --- 組み込みの操作が中で呼ぶ、ほかの定義 ---

    def odd_methods
      names = @methods.keys & IMPLICIT
      return if names.empty?

      @odd = names.flat_map { |m| @methods[m] }.uniq
      need(:odd)
      ops = table_operations(names)
      trap_operations(ops - names.map(&:to_s), :odd)
      # 自作の `<=>` などは、文面の呼び出しを中身のオブジェクトへの呼び出しにする
      @nodes.grep(Prism::CallNode).each { |n| odd_call(n) if names.include?(n.name) }
    end

    def odd_call(n)
      return if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || constant?(n.receiver) && (n.arguments&.arguments || []).all? { constant?(_1) }
      raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n) || in_heredoc?(n) || (as = n.arguments&.arguments || []).size > 1 || as.any?(Prism::SplatNode)

      t = temp
      own = @methods[n.name].uniq.map { |k| "#{t}.is_a?(#{k})" }.join(" || ")
      s = ErrorMakers::SUFFIX_NAME
      @late << [n, lambda do
        a = text(as[0]) if as[0]
        call = as[0] ? [" #{n.name} (#{a})", " #{n.name} #{s}_odd((#{a}))"] : [".#{n.name}"] * 2
        "(#{t} = (#{text(n.receiver)}); #{own} ? #{s}_body(#{t})#{call[0]} : #{s}_odd(#{t})#{call[1]})".b
      end]
    end

    # --- 足す関数 ---

    def shown_texts
      keys = (@needs || {}).keys
      s = ErrorMakers::SUFFIX_NAME
      out = []
      own = ->(v) { "#{s}_body(#{v}).#{OWN_TEXT}" }
      if @loose
        out << "def #{s}_own_str(v); t = #{own["v"]}; t.is_a?(String) ? t : #{PREFIX}out_of_model(\"to_s that does not return a String\"); end"
        out << "def #{s}_str(v) = #{loose_type("v")} ? #{s}_own_str(v) : #{s}_trap(v)" if keys.include?(:str)
        out << "def #{s}_to_text(v) = #{loose_type("v")} ? #{own["v"]} : #{s}_trap(v).to_s" if keys.include?(:to_text)
        if keys.include?(:inspect) || keys.include?(:p)
          out << "def #{s}_inspect(v, seen = []); #{PREFIX}out_of_model(\"inspect of an array that contains itself\") if seen.any? { |x| x.equal?(v) }; return \"[\#{v.map { |x| #{s}_inspect(x, seen + [v]) }.join(\", \")}]\" if v.is_a?(Array) && #{s}_in?(v); return #{s}_trap(v).inspect unless #{loose_type("v")}; " \
                 "t = #{s}_own_str(v); t.empty? ? v.class.name : t.include?(\"\\n\") ? \"#<\#{v.class.name}:\#{t.inspect}>\" : \"#<\#{v.class.name}: \#{t}>\"; end"
          out << "def #{s}_p(v); #{loose_type("v")} || v.is_a?(Array) && #{s}_in?(v) ? puts(#{s}_inspect(v)) : p(#{s}_trap(v)); v; end" if keys.include?(:p)
        end
        out.concat(trap_texts(:trap, "#{s}_in?", loose_type("v")))
      end
      out.concat(trap_texts(:odd, "#{s}_odd_in?", @odd.map { |k| "v.is_a?(#{k})" }.join(" || "))) if @odd
      out
    end

    # v か、v の中に、本体のある例外があれば止まる関数
    def trap_texts(fn, asks, type)
      s = ErrorMakers::SUFFIX_NAME
      struct = " || v.is_a?(Struct) && #{asks}(v.to_a, seen)" if code.match?(/\bStruct\b/n)
      ["def #{asks}(v, seen = []); return true if #{type}; return true if v.is_a?(Enumerator); return #{asks}(v.begin, seen) || #{asks}(v.end, seen) if v.is_a?(Range); return false#{struct} unless v.is_a?(Array) || v.is_a?(Hash); return false if seen.any? { |x| x.equal?(v) }; seen += [v]; " \
       "v.is_a?(Array) ? v.any? { |x| #{asks}(x, seen) } : !v.default_proc.nil? || #{asks}(v.default, seen) || v.any? { |k, x| #{asks}(k, seen) || #{asks}(x, seen) }; end",
       "def #{s}_#{fn}(v) = #{asks}(v) ? #{PREFIX}out_of_model(\"a method of an exception called by a built-in method\") : v"]
    end
  end
end
