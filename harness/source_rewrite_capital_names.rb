# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # 大文字で始まる名前の def と、その呼び出しの、名前を変える（docs/decisions/2026-12-27-definition-forms.md）。
  # 意味論のメソッドの名前は、小文字か `_` で始まるものだけ。
  #
  #   class S                                     class S
  #     def Integer(x) = "own #{x}"                 def __sr_name_Integer(x) = "own #{x}"
  #     def go = Integer("3")                       def go = __sr_name_Integer("3")
  #   end                                         end
  #   p S.new.go, Integer("4")                    p S.new.go, Integer("4")
  #
  # 名前が見える書き方（`methods` など）、名前で呼ぶ書き方、NoMethodError のメッセージに名前が
  # 出うるファイルは、そのままにする。
  class CapitalNamePass < Pass
    include MethodTable
    include CaughtErrors

    HIDDEN = /\b(?:__method__|caller|caller_locations|backtrace|binding|eval|method_missing|respond_to_missing\?|const_missing|instance_eval|instance_exec|class_eval|module_eval|class_exec|module_exec|methods|private_methods|
               public_methods|singleton_methods|instance_methods|private_instance_methods|public_instance_methods|method_defined\?|public_method_defined\?|private_method_defined\?|instance_method|define_method|
               define_singleton_method|undef|undef_method|remove_method|method_added|singleton_method_added|refine|TracePoint|ObjectSpace|extend|super|full_message|detailed_message)(?!\w)/xn
    # メソッドの名前を受け取る呼び出し
    NAMERS = %i[send __send__ public_send method public_method singleton_method respond_to? to_proc private public protected module_function alias_method attr attr_reader attr_writer attr_accessor
                private_class_method public_class_method to_enum enum_for inject reduce new define].freeze

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { |d| d.name.match?(/\A[A-Z]/) }
      return if defs.empty? || code.match?(HIDDEN)
      return unless defs.all? { |d| plain_def?(d) }

      names = defs.map(&:name).uniq
      return if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| names.include?(n.unescaped.to_sym) && named?(n) } || sends_unknown?

      @defs = defs.group_by(&:name)
      defs.each { |d| @edits[d] = -> { spliced(d, d.name_loc, d.location.start_offset, d.compact_child_nodes) } }
      calls = @nodes.grep(Prism::CallNode).select { |n| names.include?(n.name) }
      # 見つからないメソッドの NoMethodError のメッセージには、名前が出る
      raise GiveUp if rescues_missing? && !calls.all? { |n| found?(n) }

      calls.each { |n| call(n) }
    rescue GiveUp
      @edits.clear
    end

    # 開き直していない、トップレベルのクラスかモジュールの本体に、じかに書いた def。Kernel の関数と同じ名前でなければ、トップレベルの def も読む
    def plain_def?(d)
      return false unless d.name.match?(/\A[A-Z]\w*[?!]?\z/) && (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode))
      return d.receiver.nil? && !kernel?(d.name) if top?(d)

      body = @parent[d]
      c = body.is_a?(Prism::StatementsNode) && @parent[body]
      c && space?(c) && top?(c) && !CORE_NAMES.include?(c.name) && spaces[c.name]&.size == 1
    end

    # `Integer(x)` などの Kernel の関数の名前か
    def kernel?(name) = Kernel.private_method_defined?(name) || Kernel.method_defined?(name)

    def named?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::BlockArgumentNode)

      up.is_a?(Prism::ArgumentsNode) && @parent[up].then { |c| c.is_a?(Prism::CallNode) && NAMERS.include?(c.name) }
    end

    # 名前が文面からわからない呼び出しがあるか
    def sends_unknown?
      @nodes.of(Prism::CallNode, Prism::BlockArgumentNode).any? do |n|
        next n.expression && !(n.expression.is_a?(Prism::SymbolNode) || n.expression.is_a?(Prism::LambdaNode) || block_parameter?(n.expression)) if n.is_a?(Prism::BlockArgumentNode)

        %i[send __send__ public_send method public_method].include?(n.name) && !arguments(n)[0].is_a?(Prism::SymbolNode) || n.name == :to_proc
      end
    end

    def call(n)
      raise GiveUp if enclosing(n, Prism::DefinedNode)

      r = n.receiver
      if r.nil?
        return if kernel?(n.name) && !own?(n)
      elsif r.is_a?(Prism::ConstantReadNode) && !spaces[r.name] && CORE_NAMES.include?(r.name)
        return
      end
      @edits[n] = -> { spliced(n, n.message_loc, n.location.start_offset, n.compact_child_nodes) }
    end

    # このファイルの def か、Kernel の関数があるとわかる呼び出しか
    def found?(n)
      return n.receiver.is_a?(Prism::SelfNode) && own?(n) unless n.receiver.nil?

      kernel?(n.name) || own?(n) || @defs[n.name].any? { |d| top?(d) && unconditional_before?(d) }
    end

    # トップレベルの def の前に動く文が、定義だけか
    def unconditional_before?(d) = @root.statements.body.take_while { !_1.equal?(d) }.all? { |s| s.is_a?(Prism::DefNode) || quiet?(s) }

    # 受け手のない Kernel の関数の名前の呼び出しが、このファイルの def を呼ぶか
    def own?(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode) or return false
      d = enclosing(n, Prism::DefNode)
      # クラスの本体は、def より前に動くことがある
      raise GiveUp if d.nil? || !(spaces[c.name]&.size == 1 && spaces[c.name][0].equal?(c)) || !@parent[@parent[d]].equal?(c)

      single = !d.receiver.nil?
      owners = @defs[n.name].select { |x| x.receiver.nil? != single }.map { |x| enclosing(x, Prism::ClassNode, Prism::ModuleNode).name }
      return true if owners.include?(c.name) || (ups(c.name) & owners).any?
      raise GiveUp if owners.any? { |o| ups(o).include?(c.name) } || spaces.keys.any? { |k| ups(k).include?(c.name) && (ups(k) & owners).any? }

      false
    end

    # n の文面の、名前 loc のところだけを変える
    def spliced(n, loc, from, parts)
      before, after = parts.partition { |x| x.location.end_offset <= loc.start_offset }
      render(from, loc.start_offset, before) + "#{PREFIX}name_#{n.name}".b + render(loc.end_offset, n.location.end_offset, after)
    end
  end
end
