# frozen_string_literal: true

module SourceRewrite
  # `x.send(:m, a) { … }` を `x.m(a) { … }` に（docs/decisions/2026-12-24-builtin-blocks.md）。
  # `send` は private なメソッドも呼べるので、m が private でありえないときだけ
  class SendBlockPass < Pass
    SENDS = %i[send __send__ public_send].freeze
    # ブロックがなくても、`send` のままでは意味論が読まないもの
    ENUMERABLE = %i[tally each_with_object each_slice each_cons max min max_by min_by minmax sort_by find detect find_index sum].freeze
    PRIVATE = /\b(?:private|protected|module_function|private_class_method|refine|__method__|caller|caller_locations|backtrace)\b|\.args\b/n

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| SENDS.include?(n.name) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
      return if calls.empty? || code.match?(PRIVATE) || @src.include?("BasicObject")

      @named = method_names
      # トップレベルの def は、すべてのオブジェクトの private なメソッドになる
      @top = @nodes.grep(Prism::DefNode).select { |n| enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? }.map(&:name)
      calls.each do |n|
        m = name_of(n)
        next unless n.block.is_a?(Prism::BlockNode) || ENUMERABLE.include?(m)

        @edits[n] = -> { sent_text(n, m) } if m && !@named.include?(n.name) && !heredocs_in?(n)
      end
    end

    def name_of(n)
      a = n.arguments&.arguments&.first
      return unless (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.match?(/\A[a-z_][A-Za-z0-9_]*[?!]?\z/)

      m = a.unescaped.to_sym
      return m if m == :select && [Prism::ArrayNode, Prism::HashNode].any? { |k| n.receiver.is_a?(k) }

      m unless @top.include?(m) || Object.private_method_defined?(m) || Module.private_method_defined?(m) || m.start_with?("initialize", "respond_to_missing")
    end

    def sent_text(n, m)
      args = n.arguments.arguments.drop(1) + [n.block].grep(Prism::BlockArgumentNode)
      list = args.empty? ? "" : "(#{render(args[0].location.start_offset, args.last.location.end_offset, args)})"
      "#{text(n.receiver)}#{n.call_operator}#{m}#{list}#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
    end
  end

  # ブロックを使わない組み込みのメソッドに渡したブロックを外す。同じ名前のメソッドをこのファイルが定義していれば、使うかもしれないので外さない
  # （docs/decisions/2026-12-24-builtin-blocks.md）
  class UnusedBlockPass < Pass
    # どのクラスの同じ名前のメソッドも、ブロックを見ない（harness/builtin_block_check.rb --names が CRuby で確かめる）
    NAMES = %i[at slice dig store pop shift push append unshift prepend insert concat replace delete_at flatten flatten! compact compact! reverse reverse! rotate rotate!
               join values_at assoc rassoc transpose take first last clear slice! deconstruct to_ary sample shuffle shuffle!
               upcase upcase! downcase downcase! swapcase swapcase! capitalize capitalize! casecmp casecmp? match? start_with? end_with? include?
               strip strip! lstrip lstrip! rstrip rstrip! chomp chomp! chop chop! chr center ljust rjust succ succ! next! squeeze squeeze! tr tr! tr_s tr_s!
               delete_prefix delete_prefix! delete_suffix delete_suffix! byteslice getbyte setbyte
               size length empty? keys values key key? value? has_key? has_value? member? invert to_s to_a to_i to_f to_sym inspect hash
               abs ceil floor round truncate divmod modulo fdiv pow gcd lcm even? odd? zero? succ pred is_a? kind_of? instance_of? nil? eql? equal? frozen?].freeze
    # クラスでない組み込みの定数
    OBJECTS = %i[ENV ARGV ARGF STDIN STDOUT STDERR DATA TOPLEVEL_BINDING].freeze
    MERGES = %i[merge merge! update].freeze

    private

    def plan
      missing_constants
      calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver && (n.block.is_a?(Prism::BlockNode) || block_parameter?(n.block)) && (NAMES.include?(n.name) || merges_nothing?(n)) }
      return if calls.empty? || code.match?(/\b(?:method_missing|binding|eval)\b/n)

      named = method_names
      calls.each do |n|
        next if named.include?(n.name) || heredocs_in?(n.block) || constant?(n.receiver)

        @edits[n] = -> { dropped(n) + "\n".b * n.block.slice.b.count("\n") }
      end
    end

    # どこにも定義のない定数 C の `C.f(…) { … }`。C を読むところで NameError になるので、続きは動かない
    def missing_constants
      calls = @nodes.grep(Prism::CallNode).select { |n| n.block.is_a?(Prism::BlockNode) && n.receiver.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.receiver.name) }
      return if calls.empty? || code.match?(/\b(?:const_missing|const_set|autoload|require|require_relative|load|eval)\b/n)

      made = @nodes.filter_map { |n| n.name if [Prism::ClassNode, Prism::ModuleNode].any? { |k| n.is_a?(k) } || n.class.name.match?(/Constant(?!Read|PathNode)\w*(?:Write|Target)Node/) && n.respond_to?(:name) }
      paths = @nodes.grep(Prism::ConstantPathNode).map(&:name)
calls.each do |n|
        next if (made + paths + OBJECTS).include?(n.receiver.name) || n.receiver.name.start_with?("RUBY_")

        # クラスの中で書いた定数は、そのクラスの名前をつけて知らせる
        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        next if c && (!c.constant_path.is_a?(Prism::ConstantReadNode) || c.name.to_s.include?(PREFIX) || enclosing(c, Prism::ClassNode, Prism::ModuleNode))

        @edits[n] = -> { "raise(NameError, \"uninitialized constant #{"#{c.name}::" if c}#{n.receiver.name}\")" }
      end
    end

    def constant?(r) = r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode) || r.is_a?(Prism::SelfNode)

    # ブロックを除いた文面。`f(a, &b)` は、`&b` の前のコンマも除く
    def dropped(n)
      head = render(n.location.start_offset, n.block.location.start_offset, n.compact_child_nodes - [n.block]).rstrip
      n.block.is_a?(Prism::BlockNode) ? head : head.delete_suffix(",") + (n.closing_loc ? ")" : "")
    end

    # `&b` の b が、代入し直さない、メソッドのブロック引数か（nil か Proc なので、渡すときに例外にならない）
    def block_parameter?(b)
      return false unless b.is_a?(Prism::BlockArgumentNode) && b.expression.is_a?(Prism::LocalVariableReadNode)

      d = enclosing(b, Prism::DefNode)
      name = b.expression.name
      d&.parameters&.block&.name == name && descendants(d).none? { |x| x.respond_to?(:name) && x.name == name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)|(?:Required|Optional|Rest|Keyword)\w*Parameter/) }
    end

    # `h.merge { … }`・`h.merge({}) { … }` は、ブロックを呼ばない
    def merges_nothing?(n)
      as = n.arguments&.arguments || []
      MERGES.include?(n.name) && as.all? { |a| a.is_a?(Prism::HashNode) && a.elements.empty? }
    end
  end

  # 引数の数でブロックを使わないと決まる Enumerable のメソッドの呼び出しから、ブロックを外す: `xs.inject(1, :+) { … }`・`xs.count(1) { … }`。
  # CRuby は警告だけを出し、一度もブロックを呼ばない。String の count も同じ（docs/decisions/2026-12-29-array-hash-rest.md）
  class CountedBlockPass < UnusedBlockPass
    UNUSED = { inject: 2, reduce: 2, count: 1, entries: 0 }.freeze

    def self.unused?(n)
      as = n.arguments&.arguments || []
      n.receiver && n.block && UNUSED[n.name] == as.size && as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].include?(a.class) }
    end

    def self.changes?(source)
      source.b.match?(/\b(?:inject|reduce|count|entries)\b/n) && SourceRewrite.apply(source, [self]) != SourceRewrite.apply(source, [])
    end

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| self.class.unused?(n) && (n.block.is_a?(Prism::BlockNode) || block_parameter?(n.block)) }
      return if calls.empty? || code.match?(/\b(?:method_missing|binding|eval)\b/n)

      named = method_names
      calls.each do |n|
        @edits[n] = -> { dropped(n) + "\n".b * n.block.slice.b.count("\n") } unless named.include?(n.name) || heredocs_in?(n.block) || constant?(n.receiver)
      end
    end
  end
end
