# frozen_string_literal: true

require_relative "source_rewrite_core_calls"

module SourceRewrite
  # どのオブジェクトも持つメソッドの、短い書き方（docs/decisions/2026-12-28-late-calls.md）。関数は library_sources/core_calls.rb。
  #
  #   def f = __method__      def f = :f
  #   fail E, "x"             raise E, "x"
  #   equal?(x)               self.equal?(x)
  #   pp x                    p(__sr_shown(x))
  #   H = Hash; H.new(0)      H = Hash; Hash.new(0)
  #   { |_a, _a| _a }         { |_a, __sr_1| _a }
  #
  # `alias` と `define_method` を読み替える段より前に置く。`__method__` は、付け替える前の名前を答える。
  class SelfCallPass < Pass
    include Prelude
    include DefinedNames

    UNIVERSAL = %i[clone dup eql? equal? frozen? hash inspect instance_variable_defined? instance_variable_get instance_variable_set
                   instance_variables itself nil? object_id remove_instance_variable].freeze
    DEFINERS = %i[define_method define_singleton_method].freeze
    # ブロックの self と、動いているメソッドを、ほかのものに変えうる呼び出し
    MOVED = /\b(?:define_method|define_singleton_method)\b[^\n{]*&|\bBasicObject\b|\brefine\b/n
    # pp が、値の inspect のほかに見るもの
    PRINTED = /\b(?:pretty_print\w*|PP|COLUMNS)\b/n
    SHOWN = %i[inspect to_s p pp class nil? each size lines include? all? is_a? == first last begin end].freeze

    private

    def plan
      repeated
      calls = @nodes.grep(Prism::CallNode).reject { |n| heredocs_in?(n) }
      return if calls.empty? || code.match?(/\bBasicObject\b|\brefine\b/n)

      calls.each do |n|
        n.receiver ? aliased(n) : bare(n)
      end
      prepend_definitions { shown_text } if @shown
    end

    # 2度書いた引数 `|_a, _a|` の値は、1つ目のもの。並べて書いた、必須の引数だけを直す（既定の値と分解する引数は、1つ目に代入される）
    def repeated
      @nodes.each do |n|
        next unless n.respond_to?(:repeated_parameter?) && n.repeated_parameter?

        ps = @parent[n]
        next unless ps.is_a?(Prism::ParametersNode) && n.is_a?(Prism::RequiredParameterNode)
        next if descendants(ps).any? { |x| !x.equal?(n) && x.respond_to?(:repeated_parameter?) && x.name == n.name && !(x.is_a?(Prism::RequiredParameterNode) && @parent[x].equal?(ps)) }

        name = temp
        @edits[n] = -> { name }
      end
    end

    def bare(n)
      case n.name
      when :__method__, :__callee__ then current(n)
      when :fail then failing(n)
      when :pp then printed(n)
      when *UNIVERSAL then @edits[n] = -> { "self.#{inner(n)}" }
      end
    end

    # --- `__method__` ---

    def current(n)
      return if n.arguments || n.block || names.include?(n.name) || code.match?(MOVED)

      name = current_name(n)
      return if name == :unknown || (n.name == :__callee__ && name && renamed.include?(name))

      # `__method__ || raise` の右は動かない
      up = @parent[n]
      n = up if name && up.is_a?(Prism::OrNode) && up.left.equal?(n)
      @edits[n] = -> { name ? name.inspect : "nil" }
    end

    # n のところで動いているメソッドの、定義したときの名前。メソッドの外なら nil
    def current_name(n)
      while (n = @parent[n])
        case n
        when Prism::DefNode then return n.name.to_s.ascii_only? ? n.name : :unknown
        when Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then return nil
        when Prism::BlockNode
          c = @parent[n]
          next unless c.is_a?(Prism::CallNode)
          # 別のメソッドの本体になりうるブロック
          return :unknown if %i[class_eval class_exec module_eval module_exec instance_eval instance_exec new].include?(c.name)
          next unless DEFINERS.include?(c.name)

          a = c.arguments&.arguments&.first
          return a.is_a?(Prism::SymbolNode) && a.unescaped.ascii_only? ? a.unescaped.to_sym : :unknown
        end
      end
    end

    # 2つ以上の名前を持ちうるメソッドの、元の名前
    def renamed
      @renamed ||= @nodes.of(Prism::AliasMethodNode, Prism::CallNode).flat_map do |n|
        if n.is_a?(Prism::AliasMethodNode) then n.old_name.is_a?(Prism::SymbolNode) ? [n.old_name.unescaped.to_sym] : all_names
        elsif n.name == :alias_method then (a = n.arguments&.arguments&.[](1)).is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? [a.unescaped.to_sym] : all_names
        elsif %i[instance_method method public_method public_instance_method].include?(n.name) then all_names
        else []
        end
      end.uniq
    end

    def all_names = @nodes.grep(Prism::DefNode).map(&:name)

    # --- `fail` ---

    def failing(n)
      return if names.include?(:raise) || names.include?(:fail) && !main_only?(n) || local?(:raise) || code.match?(/<\s*(?:::)?(?:Thread|Fiber)\b|\bclass\s+(?:Thread|Fiber)\b/n)

      @edits[n] = -> { "raise#{render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes)}" }
    end

    # n の self が main で、`fail` を定義するのは main から見えないふつうのクラスだけか
    def main_only?(n)
      enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? && !code.match?(/\b(?:instance_eval|instance_exec|define_method|define_singleton_method|alias\w*|attr\w*)\b/n) &&
        !strings_named?(:fail) && @nodes.grep(Prism::DefNode).select { _1.name == :fail }.all? { |d| (c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode)).is_a?(Prism::ClassNode) && !CORE_NAMES.include?(c.name) }
    end

    def local?(name) = @nodes.any? { |n| n.respond_to?(:locals) && n.locals.include?(name) }

    # --- `pp` ---

    def printed(n)
      as = n.arguments&.arguments || []
      return if n.block || names.intersect?(%i[p pp]) || local?(:p) || code.match?(PRINTED) || helpers_redefined? || core_shown?
      return if as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) }

      return @edits[n] = -> { "nil" } if as.empty?

      @shown = true
      @edits[n] = lambda do
        "p(#{as.map { |a| a.is_a?(Prism::SplatNode) ? "*#{PREFIX}all_shown([*(#{text(a.expression)})])" : "#{PREFIX}shown((#{text(a)}))" }.join(", ")})"
      end
    end

    # 組み込みのクラスに、値の見せ方を決めるメソッドを定義しているか
    def core_shown?
      @nodes.grep(Prism::DefNode).any? do |d|
        next unless SHOWN.include?(d.name)

        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        # トップレベルの def は、組み込みのクラスが自分で持つメソッドには効かない
        next %i[class is_a? nil? ==].include?(d.name) if c.nil? && d.receiver.nil?

        c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::ClassNode) && (CORE_NAMES.include?(c.name) || c.superclass && CORE_NAMES.include?(c.superclass.slice.to_sym)) || CORE_NAMES.include?(d.receiver&.slice&.to_sym)
      end || names.intersect?(SHOWN) && (code.match?(/\b(?:prepend|class_eval|instance_eval|class_exec)\b/n) || @nodes.grep(Prism::CallNode).any? { |n| defines_shown?(n) })
    end

    def defines_shown?(n)
      return false unless (DEFINERS + [:alias_method]).include?(n.name)

      a = n.arguments&.arguments&.first
      !a.is_a?(Prism::SymbolNode) || SHOWN.include?(a.unescaped.to_sym)
    end

    def shown_text
      defs = CoreCallPass.pieces.functions
      Pieces.closure(defs, %i[__sr_shown __sr_all_shown]).map { Pieces.line(defs[_1]) }.join.b
    end

    # --- 組み込みのクラスの別名 ---

    # `H = Hash` の後の `H.new(…)`
    def aliased(n)
      r = n.receiver
      return unless n.name == :new && r.is_a?(Prism::ConstantReadNode) && (k = aliases[r.name]) && r.location.start_offset > k[1]

      @edits[r] = -> { k[0].to_s }
    end

    # トップレベルで1度だけ、組み込みのクラスを入れた定数の名前 => [クラスの名前, その文の終わり]
    def aliases
      @aliases ||= begin
        given = @nodes.select { |n| n.class.name.match?(/::Constant\w*(?:Write|Target)Node\z/) }
        made = @nodes.of(Prism::ClassNode, Prism::ModuleNode).map(&:name)
        written = given.map { |n| n.respond_to?(:target) ? n.target.name : n.name }
        given.grep(Prism::ConstantWriteNode).filter_map do |w|
          k = w.value.name if w.value.is_a?(Prism::ConstantReadNode)
          next unless k && (written + made).count(w.name) == 1 && !written.include?(k) && CORE_NAMES.include?(k) && Object.const_get(k).is_a?(Class)
          next unless @root.statements.body.any? { _1.equal?(w) } && !nested?(k)

          [w.name, [k, w.location.end_offset]]
        end.to_h
      end
    end

    # モジュールやクラスの中で、同じ名前のクラスを定義しているか
    def nested?(k) = @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| c.name == k && !@parent[@parent[c]].is_a?(Prism::ProgramNode) }

    # このファイルが定義するメソッドの名前。文字列や Symbol で書いたものも、定義かもしれないものとして数える
    def names = @names ||= defined_names | symbols_defined | %i[fail raise p pp __method__ __callee__].select { strings_named?(_1) }

    def strings_named?(name) = @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { _1.unescaped == name.to_s }
  end
end
