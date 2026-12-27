# frozen_string_literal: true

module SourceRewrite
  # 入れものの中身を変えうる式
  module Changing
    # 中身を変えるメソッド
    CHANGES = %i[<< []= push append unshift prepend insert concat replace store update merge! add fill clear send __send__ public_send instance_exec instance_eval].freeze

    private

    # 式 x が、入れものの中身を変えうるか。own は、中で変えうるこのファイルのメソッドの名前
    def changes?(x, own) = (x.is_a?(Prism::CallNode) && (CHANGES.include?(x.name) || x.name.end_with?("!") || own.include?(x.name))) || x.class.name.match?(/Index\w*WriteNode|IndexTargetNode|YieldNode/)
  end

  # `Array`・`Hash`・`String` を継承するクラスが定義し直したメソッドを、組み込みの操作が中で呼びうるときの、止まる印
  # （docs/decisions/2026-12-24-core-bases.md）。CorePass（source_rewrite_core.rb）の一部で、そのメソッドを使う。
  #
  #   class Name < String; def ==(o) = true; end
  #   xs.include?(x)                             __sr_trap_eq(xs).include?(__sr_trap_eq(x))
  #
  # `__sr_trap_eq(v)` は、v が Name の値か、それを中に持つ配列・Hash・Range なら意味論の対象外で止まり、ほかの値はそのまま返す。
  # 組み込みが中で呼ぶのは、受け手・引数・ブロックが返した値と、その中身のメソッドだけなので、止まらなければ、置き換えは結果に関係しない。
  module CoreTraps
    include Changing

    # ブロックが返した値を、比べたりキーにしたりしないもの
    PLAIN_BLOCKS = %w[any? all? none? one? count index find_index rindex delete sort sort! min max minmax new include? member? each each_with_index each_with_object map collect each_slice
                      each_cons each_entry reverse_each select filter reject find detect partition flat_map collect_concat filter_map take_while drop_while find_all cycle dig fetch].freeze
    # ブロックが返した値を比べる・キーにするもの
    KEYED_BLOCKS = %w[sort_by sort_by! min_by max_by minmax_by group_by uniq uniq! sum].freeze
    # 値を書く所のある構文
    PLACES = {
      "%case" => ->(n) { n.is_a?(Prism::CaseNode) ? [n.predicate] : n.is_a?(Prism::WhenNode) ? n.conditions : [] },
      "%hash" => ->(n) { n.is_a?(Prism::HashNode) ? n.elements.map { |e| e.is_a?(Prism::AssocNode) ? e.key : nil } : [] },
      "%range" => ->(n) { n.is_a?(Prism::RangeNode) ? [n.left, n.right].compact : [] },
      "%splat" => ->(n) { n.is_a?(Prism::SplatNode) ? [n.expression] : [] },
      "%for" => ->(n) { n.is_a?(Prism::ForNode) ? [n.collection] : [] },
      "%interp" => ->(n) { n.is_a?(Prism::EmbeddedStatementsNode) && n.statements ? [n.statements.body.last] : n.is_a?(Prism::EmbeddedVariableNode) ? [nil] : [] },
      "%rescue" => ->(n) { n.is_a?(Prism::RescueNode) ? n.exceptions.reject { |e| e.is_a?(Prism::ConstantReadNode) || e.is_a?(Prism::ConstantPathNode) } : [] },
      "%masgn" => ->(n) { n.is_a?(Prism::MultiWriteNode) ? [n.value] : n.is_a?(Prism::MultiTargetNode) ? [nil] : [] },
      "%block_arg" => ->(n) { n.is_a?(Prism::BlockArgumentNode) && n.expression && !n.expression.is_a?(Prism::SymbolNode) ? [n.expression] : [] }
    }.freeze
    # 値が、受け手と引数のほかの所にあるもの（例外の中、`$,` など）
    HIDDEN_VALUES = %w[message full_message detailed_message pp warn raise format printf sprintf define_method].freeze

    private

    # 継承したクラス n が定義した name を、組み込みの操作が中で呼びうるとき、その操作に印をつけられるなら true
    def trap(n, name)
      return false unless @subs.key?(n.name) && !ImplicitCalls::ALWAYS.include?(name)

      ops = implicit_operations(core(n.name), name)
      return false unless ops.all? { |op| PLACES.key?(op) || (op.match?(/\A(?:[A-Za-z]\w*[?!]?|[^\w%]+|%)\z/) && !HIDDEN_VALUES.include?(op)) }

      ops.each { |op| ((@traps ||= {})[op] ||= {})[name] = true }
      (@trapped ||= {})[name] = [*@trapped&.[](name), n.name]
      true
    end

    # 組み込みが k の値の name を中で呼びうる操作のうち、このファイルが使うもの。表は、組み込みのクラスを開いて測ったもので、String などそのものの値に
    # だけ使う近道がキーの比べ方にはあるので、継承したクラスの hash と eql? には、どのクラスで測ったものも合わせる。キーを比べる操作は、
    # hash と eql? を続けて呼ぶ
    def implicit_operations(k, name)
      key = key_method?(k, name)
      names = key ? %w[hash eql?] : [name.to_s]
      # 表は、1つのクラスの値どうしの max などを、並べ替えと別に数えていない
      sorts = compares_by_equal?(k, name) ? %w[max min minmax].select { |op| used_operation?(op) } : []
      sorts | names.flat_map { |m| (IMPLICIT_CALLERS[m] || {}).to_a }.flat_map do |classes, ops|
        next [] unless classes.split.any? { |c| key || (c == "Object" && compares_by_equal?(k, name)) || reaches_value?(k, Object.const_get(c), name) }

        ops.split.select { |op| used_operation?(op) && !spelled?(name, op) }.map { _1.sub(/(?<=.)@[A-Z]\w+\z/, "") }
      end.uniq
    end

    # Object の `<=>` は `==` を呼ぶ。Hash は自分の `<=>` を持たない
    def compares_by_equal?(k, name) = name == :== && @subs.value?(k) && k.instance_method(:<=>).owner.equal?(Kernel)

    def key_method?(k, name) = @subs.value?(k) && %i[hash eql?].include?(name)

    # 呼び出しの書き換えが全部決まった後に、印を重ねる
    def set_traps
      return if @traps.nil?
      # 中身を見られない入れもの
      raise GiveUp if code.match?(/\b(?:Struct|Data|Set|to_set|Enumerator|Enumerable|to_enum|enum_for|lazy|ObjectSpace)\b/n) || @nodes.grep(Prism::CallNode).any? { |n| enumerator?(n) }

      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| changes_midway?(n) }

      places = @traps.slice(*PLACES.keys)
      calls = @traps.reject { |op, _| PLACES.key?(op) }.transform_keys(&:to_sym)
      @nodes.each do |n|
        places.each { |op, names| PLACES[op].(n).each { |x| x.nil? ? raise(GiveUp) : trap_value(x, names.keys) } }
        case n
        when Prism::CallNode
          trap_call(n, calls[n.name]) if calls.key?(n.name)
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode
          names = [calls[:[]], calls[:[]=]].compact.flat_map(&:keys).uniq
          raise GiveUp if n.is_a?(Prism::IndexOperatorWriteNode) && calls.key?(n.binary_operator)

          [n.receiver, *n.arguments&.arguments].each { |x| trap_value(x, names) } unless names.empty?
        else raise GiveUp if called_names(n).any? { calls.key?(_1) }
        end
      end
    end

    # 組み込みが中で呼ぶ、ふつうのクラスのメソッドが、印をつけた後で入れものの中身を変えうるか
    def changes_midway?(d)
      return false unless d.is_a?(Prism::DefNode) && @trapped.key?(d.name) && !@subs.key?(owner_class(d)&.name)

      own = @nodes.grep(Prism::DefNode).map(&:name)
      descendants(d).any? { |x| changes?(x, own - [d.name]) }
    end

    def trap_call(n, names)
      # name 自身の呼び出しは、値そのものなら足したメソッドに行く。組み込みのものは中身のメソッドを呼ぶ
      return own_inspect(n) if n.name == :p && n.receiver.nil? && names.key?(:inspect)

      own, others = names.keys.partition { _1 == n.name }
      raise GiveUp if n.receiver.nil? && enclosing(n, Prism::DefNode)&.then { |d| @methods.any? { _1.node.equal?(d) } } && !Object.private_method_defined?(n.name)

      # 引数を求める間に、もう印をつけた受け手の中身が変わりうる
      changing = @nodes.grep(Prism::DefNode).select { |d| descendants(d).any? { |x| changes?(x, []) } }.map(&:name)
      raise GiveUp if n.receiver && !fixed_value?(n.receiver) && (n.arguments&.arguments || []).any? { |a| descendants(a).any? { |x| changes?(x, changing) } }

      [n.receiver, *n.arguments&.arguments].compact.each do |x|
        next if x.is_a?(Prism::ConstantReadNode) && class_name?(x.name)

        trap_value(x, others)
        # 組み込みの `==`・`<=>`・dig は、中身をたどる関数に書き出してある（source_rewrite_implicit.rb）
        trap_value(x, own - %i[== <=> dig], inside: true)
      end
      case n.block
      when nil then nil
      when Prism::BlockNode
        next_ok = PLAIN_BLOCKS.include?(n.name.to_s)
        raise GiveUp unless next_ok || KEYED_BLOCKS.include?(n.name.to_s)
        return if next_ok

        last = n.block.body.is_a?(Prism::StatementsNode) ? n.block.body.body.last : raise(GiveUp)
        raise GiveUp if descendants(n.block).any? { |x| x.is_a?(Prism::NextNode) || x.is_a?(Prism::BreakNode) }

        trap_value(last, names.keys)
      else raise GiveUp
      end
    end

    # 定数 name が、組み込みのクラスか、このファイルのクラス・モジュールの名前か
    def class_name?(name) = CORE_NAMES.include?(name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == name } && @nodes.grep(Prism::ConstantWriteNode).none? { |c| c.name == name }

    # `p x` は、x の inspect を出力して x を返す。中身の inspect は止まる
    def own_inspect(n)
      as = n.arguments&.arguments || []
      return if as.empty?
      raise GiveUp if n.block || heredocs_in?(n) || @edits[n] || as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } }

      as.each { |x| trap_value(x, @traps["p"].keys - [:inspect]) }
      inner = "#{PREFIX}trap_in_#{SourceRewrite.plain_name(:inspect)}"
      (@trap_used ||= {})[inner] = [:inspect, true]
      @shows = helper(:inspect, 0, nil)
      @edits[n] = -> { as.size == 1 ? "#{PREFIX}show(#{argument_text(as[0])})" : "[#{as.map { argument_text(_1) }.join(", ")}].each { |v| #{PREFIX}show(v) }" }
    end

    def show_helper
      return [] unless @shows

      own = @trapped[:inspect].uniq.map { |k| "#{PREFIX}is_#{k}(v)" }.join(" || ")
      ["def #{PREFIX}show(v); if #{own}; s = #{@shows}(v); puts(s.is_a?(String) ? s : #{PREFIX}out_of_model(\"inspect that does not return a String\")); else; p(#{PREFIX}trap_in_#{SourceRewrite.plain_name(:inspect)}(v)); end; v; end"]
    end

    # x の値に印をつける。`*xs` は中の配列に
    def trap_value(x, names, inside: false)
      x = x.expression || raise(GiveUp) if x.is_a?(Prism::SplatNode)
      return if names.empty? || fixed_value?(x) || x.is_a?(Prism::InterpolatedStringNode)
      raise GiveUp if x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::ForwardingArgumentsNode) || x.is_a?(Prism::BlockArgumentNode) || heredocs_in?(x) || in_heredoc?(x)

      names.each do |name|
        fn = "#{PREFIX}trap_#{"in_" if inside}#{SourceRewrite.plain_name(name)}"
        (@trap_used ||= {})[fn] = [name, inside]
        was = @edits[x]
        @edits[x] = -> { "#{fn}(#{was ? instance_exec(&was) : inner(x)})" }
      end
    end

    def trap_helpers
      return [] if @trap_used.nil?

      @trap_used.values.map(&:first).uniq.map do |name|
        fn = "#{PREFIX}has_#{SourceRewrite.plain_name(name)}"
        "def #{fn}(v, seen = []) = #{@trapped[name].uniq.map { |k| "#{PREFIX}is_#{k}(v) || " }.join}#{fn}_in(v, seen); " \
          "def #{fn}_in(v, seen = []); return v.is_a?(Range) && (#{fn}(v.begin, seen) || #{fn}(v.end, seen)) unless v.is_a?(Array) || v.is_a?(Hash); " \
          "return false if seen.any? { |x| x.equal?(v) }; seen << v; " \
          "v.is_a?(Array) ? v.any? { |x| #{fn}(x, seen) } : v.any? { |k, x| #{fn}(k, seen) || #{fn}(x, seen) }; end"
      end + @trap_used.map do |fn, (name, inside)|
        "def #{fn}(v) = #{PREFIX}has_#{SourceRewrite.plain_name(name)}#{"_in" if inside}(v) ? #{PREFIX}out_of_model(\"#{name} of a subclass of a built-in class called by a built-in method\") : v"
      end + show_helper
    end
  end
end
