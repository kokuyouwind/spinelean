# frozen_string_literal: true

require_relative "source_rewrite_send"

module SourceRewrite
  # 名前を書いて送る、組み込みのメソッドの呼び出しを、ふつうの呼び出しにする（docs/decisions/2026-12-27-runtime-calls.md）。
  #
  #   xs.send(:first, 2)             xs.first(2)
  #   xs.__send__(:map) { … }        xs.map() { … }
  #   n.send(:+, 1)、a.send(:[], 0)  (n + (1))、a[0]
  #   5.send(:Integer, "18")         Integer("18")
  #   o.send(:helper, 1)             helper(1)（トップレベルの def で、self を使わないもの）
  #   o.send(:public_send, :f)       o.public_send(:f)
  #
  # このファイルのクラスが定義する名前は、元のまま意味論が読む。
  class CoreSendPass < Pass
    SENDS = %i[send __send__ public_send].freeze
    NAME = /\A[a-z_]\w*[?!]?\z/
    UNARY = { "-@" => "-", "+@" => "+", "~" => "~", "!" => "!" }.freeze
    # 受け手を使わない Kernel の関数。puts などは IO の public なメソッドでもあるので、受け手がリテラルのときだけ
    FUNCTIONS = %w[Integer Float String Array Rational Complex format sprintf raise].freeze
    PRINTERS = %w[puts p print].freeze
    LITERALS = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].freeze

    # `private :size` のように、名前を渡して見え方を変えるもの
    HIDES = %i[private protected private_class_method module_function].freeze

    # 名前を書いてメソッドを定義し、その名前を返すもの（`private attr_reader :x`）
    DEFINES = %i[attr_reader attr_writer attr_accessor attr define_method alias_method].freeze

    # 組み込みのクラスとモジュールが、public か private に持つ名前（モジュールの private は、include したファイルでだけ見える）
    def self.core(kind, type)
      (@core ||= {})[[kind, type]] ||= CORE_NAMES.select { Object.const_defined?(_1) }.to_h { [_1, Object.const_get(_1)] }.select { |_, c| c.instance_of?(type) }
                                                 .transform_values { |c| c.public_send("#{kind}_instance_methods", false).map(&:to_s) }
    end

    # harness/ast.rb は、ここで真になるファイルを、そのまま読めても書き換えて読む
    def self.changes?(source) = source.b.match?(/\b(?:send|__send__|public_send)\b/n) && SourceRewrite.apply(source, [self]) != source

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| SENDS.include?(n.name) && n.receiver && n.arguments && name_literal?(n.arguments.arguments[0]) }
      # ソケットの send は、データを送るメソッド
      return if calls.empty? || (method_names & SENDS).any? || code.match?(SendPass::GIVE_UP) || sends_redefined?

      @defs = @nodes.grep(Prism::DefNode).group_by { _1.name.to_s }
      @symbols = @nodes.grep(Prism::CallNode).select { |c| c.receiver.nil? || c.receiver.is_a?(Prism::ConstantReadNode) }
                       .select { |c| %i[attr_reader attr_writer attr_accessor define_method alias_method new define attr].include?(c.name) }
                       .flat_map { |c| (c.arguments&.arguments || []).select { name_literal?(_1) }.flat_map { [_1.unescaped, "#{_1.unescaped}="] } }
      hides = @nodes.grep(Prism::CallNode).select { |c| HIDES.include?(c.name) && c.receiver.nil? && c.arguments }.flat_map { _1.arguments.arguments }
      return unless hides.all? { |a| a.is_a?(Prism::DefNode) || name_literal?(a) || a.is_a?(Prism::CallNode) && DEFINES.include?(a.name) && a.receiver.nil? && a.arguments&.arguments.to_a.all? { name_literal?(_1) } }

      @symbols += hides.select { name_literal?(_1) }.map(&:unescaped)
      @symbols += @nodes.grep(Prism::AliasMethodNode).filter_map { |a| a.new_name.unescaped if a.new_name.is_a?(Prism::SymbolNode) }
      calls.each { |n| direct(n) unless heredocs_in?(n) }
    end

    # `attr :send`・`define_method("s" + "end")` のように、send の仲間を定義しうるか。名前を値として書くもの（送る名前のほか）は、どれも定義とみなす
    def sends_redefined?
      sent = @nodes.grep(Prism::CallNode).select { |n| SENDS.include?(n.name) }.flat_map { _1.arguments&.arguments.to_a }
      return true if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| SENDS.any? { |s| s.to_s == n.unescaped } && sent.none? { |a| a.equal?(n) } }

      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless DEFINES.include?(n.name) || n.name == :define_singleton_method

        as = n.arguments&.arguments.to_a
        !(n.name.start_with?("attr") ? as : as.first(1)).all? { name_literal?(_1) }
      end
    end

    def direct(n)
      as = n.arguments.arguments
      how = n.name
      # `o.send(:send, :f)` は、内側の名前で送るのと同じ
      while as[1] && SENDS.include?(as[0].unescaped.to_sym) && name_literal?(as[1])
        how = as[0].unescaped.to_sym if how != :public_send || as[0].unescaped != "public_send"
        as = as.drop(1)
      end
      return if n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)

      name = as[0].unescaped
      return if @symbols.include?(name) || core_private?(name)

      body = call_text(n, how, name, as.drop(1))
      @edits[n] = body if body
    end

    # 組み込みのメソッドとして private でもありうる名前。send は呼べて、ふつうの呼び出しは NoMethodError になる
    def core_private?(name)
      return false if Object.private_method_defined?(name)

      self.class.core(:private, Class).each_value.any? { _1.include?(name) } ||
        self.class.core(:private, Module).any? { |m, names| names.include?(name) && code.match?(/\b(?:include|extend|prepend)\b.*\b#{m}\b/n) }
    end

    # Object と Kernel のほかの組み込みのクラスかモジュールが持つ名前か
    def core_owned?(name)
      %w[public private].product([Class, Module]).any? { |k, t| self.class.core(k, t).any? { |c, names| !%i[Object Kernel].include?(c) && names.include?(name) } }
    end

    def call_text(n, how, name, as)
      plain = as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } && n.block.nil? && !n.safe_navigation?
      return function_text(n, how, name, as) if @defs.key?(name) || Object.private_method_defined?(name)

      case name
      when "[]" then plain && as.any? ? -> { "#{text(n.receiver)}[#{list(as)}]" } : nil
      when "[]=" then plain && as.size == 2 ? -> { "(#{text(n.receiver)}[#{sent_index(text(as[0]))}] = #{text(as[1])})" } : nil
      when *UNARY.keys then plain && as.empty? ? -> { "(#{UNARY[name]}(#{text(n.receiver)}))" } : nil
      when *SendPass::OPERATORS then plain && as.size == 1 ? -> { "((#{text(n.receiver)}) #{name} (#{text(as[0])}))" } : nil
      when NAME then name.match?(SendPass::REFLECTIVE) ? nil : -> { "#{text(n.receiver)}#{n.call_operator}#{name}(#{list(as, n.block)})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}" }
      end
    end

    # Object の private なメソッド: Kernel の関数と、トップレベルの def。組み込みのクラスが同じ名前の public のメソッドを持つなら、受け手しだい
    def function_text(n, how, name, as)
      return if how == :public_send || n.safe_navigation?

      ds = @defs[name]
      return if ds ? core_owned?(name) : name == "raise" && code.match?(/\b(?:Fiber|Thread)\b/n)

      ok = if ds then enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? && ds.size == 1 && ds[0].receiver.nil? && enclosing(ds[0], Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode).nil? && !uses_self?(ds[0])
           else FUNCTIONS.include?(name) || (PRINTERS.include?(name) && LITERALS.any? { _1 === n.receiver })
           end
      return unless ok

      -> { "(#{"#{text(n.receiver)}; " unless LITERALS.first(4).any? { _1 === n.receiver }}#{name}(#{list(as, n.block)})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)})" }
    end

    def list(as, block = nil) = [*as, *(block if block.is_a?(Prism::BlockArgumentNode))].map { text(_1) }.join(", ")

    # 本体が self に頼るか。受け手のない呼び出しは、このファイルが定義しない Kernel の関数と、自分だけを許す
    def uses_self?(d)
      descendants(d).any? do |x|
        x.is_a?(Prism::SelfNode) || x.class.name.include?("InstanceVariable") ||
          (x.is_a?(Prism::CallNode) && x.receiver.nil? && x.name != d.name && (@defs.key?(x.name.to_s) || @symbols.include?(x.name.to_s))) ||
          (x.is_a?(Prism::CallNode) && x.receiver.nil? && x.name != d.name && !FUNCTIONS.include?(x.name.to_s) && !PRINTERS.include?(x.name.to_s))
      end
    end
  end
end
