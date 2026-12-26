# frozen_string_literal: true

require "prism"

# トップレベルのインスタンス変数（docs/decisions/2026-12-25-method-places.md）。
module SourceRewrite
  # 文面のそれぞれのところで、self が main か、ほかのものかを決める
  module SelfPlace
    # ブロックの self を、受け手などに替える組み込みのメソッド
    REBINDING = %i[instance_eval instance_exec class_eval class_exec module_eval module_exec define_method define_singleton_method].freeze
    MADE_BY_BLOCK = %i[Class Module Struct Data].freeze

    # メソッドを名前で呼ぶもの
    BY_NAME = %i[send __send__ public_send method public_method instance_method].freeze

    # 組み込みのメソッドや構文が中で呼ぶ名前のうち、IMPLICIT_CALLERS で測っていないもの
    HOOKS = (%i[initialize initialize_copy initialize_dup initialize_clone method_missing respond_to? respond_to_missing? to_path to_io marshal_dump marshal_load
                _dump exception message detailed_message full_message backtrace set_backtrace] +
             (Module.private_instance_methods + BasicObject.private_instance_methods).grep(/ed\z|\Aappend_|\Aextend_|\Aprepend_|\Aconst_/)).freeze

    private

    def last_name(n) = n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode) ? n.name : nil

    # n の self が決まる場所。:main、:other（main でないもの）、:unknown、トップレベルの def（呼んだところの self になる）のどれか
    def place(n)
      child = n
      while (n = @parent[n])
        case n
        # `def @x.f` の @x は、外側の self
        when ->(d) { d.is_a?(Prism::DefNode) && child.equal?(d.receiver) } then nil
        when Prism::ClassNode, Prism::ModuleNode
          # `class C < e` の e は、外側の self
          return :other if child.equal?(n.body)
        when Prism::SingletonClassNode
          return :other if child.equal?(n.body)
        when Prism::DefNode
          out = place(n)
          return out if n.receiver.is_a?(Prism::SelfNode) && out.is_a?(Symbol)
          return n.receiver.is_a?(Prism::SelfNode) ? :unknown : :other if n.receiver

          return out == :other ? :other : n
        when Prism::BlockNode, Prism::LambdaNode
          at = block_place(n)
          return at if at
        end
        child = n
      end
      :main
    end

    # ブロック b の中の self。外側と同じなら nil
    def block_place(b)
      c = @parent[b]
      c = @parent[c] if c.is_a?(Prism::ArgumentsNode)
      c = nil unless c.is_a?(Prism::CallNode)
      return :unknown if c && REBINDING.include?(c.name) && own_names[c.name]
      if c && REBINDING.include?(c.name) && (b.is_a?(Prism::BlockNode) || c.name.start_with?("define"))
        return c.receiver.nil? && c.name != :define_method ? :unknown : :other
      end
      if c && b.is_a?(Prism::BlockNode) && %i[new define].include?(c.name)
        return :other if MADE_BY_BLOCK.include?(last_name(c.receiver))
        return :unknown unless last_name(c.receiver)
      end
      # 値にしたブロックの self を替えるところがあると、組み込みのメソッドにそのまま渡したブロックのほかは、どれが替わるかわからない
      :unknown if rebound_values? && !(c && b.is_a?(Prism::BlockNode) && BUILTIN[c.name] && !own_names[c.name] && !%i[new proc lambda].include?(c.name))
    end

    def rebound_values?
      return @rebound_values if defined?(@rebound_values)

      @rebound_values = @nodes.grep(Prism::CallNode).any? do |c|
        next false unless c.is_a?(Prism::CallNode) && (REBINDING.include?(c.name) || (%i[new define].include?(c.name) && (c.receiver.nil? || last_name(c.receiver).nil? || MADE_BY_BLOCK.include?(last_name(c.receiver)))))

        value = c.name.start_with?("define_") && c.arguments && c.arguments.arguments.size > 1 && !c.arguments.arguments[1].is_a?(Prism::LambdaNode)
        value || (c.block.is_a?(Prism::BlockArgumentNode) && !c.block.expression.is_a?(Prism::SymbolNode))
      end
    end

    def own_names = @own_names ||= @nodes.grep(Prism::DefNode).to_h { [_1.name, true] }

    # トップレベルの def のうち、main でないものを self にして呼ばれるかもしれない名前
    def tainted
      return @tainted if @tainted

      tops = @nodes.grep(Prism::DefNode).select { |d| d.receiver.nil? && place(d) != :other }.to_h { [_1.name, true] }
      names, edges = [], Hash.new { |h, k| h[k] = [] }
      strings = code.match?(/\b(?:to_sym|intern|to_proc|inject|reduce|#{BY_NAME.join("|")})\b/n)
      names += tops.keys if code.match?(/(?<![\w.])public(?!\w)/n)
      # Ruby が中で呼ぶ名前。main の外の値にも足される
      names += tops.keys.select { |f| IMPLICIT_CALLERS.key?(f.to_s) || HOOKS.include?(f) }
      @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode, Prism::SuperNode, Prism::ForwardingSuperNode).each do |n|
        case n
        when Prism::CallNode
          own = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
          called(place(n), n.name, names, edges) if own && tops[n.name] && !own_method?(n)
          if BY_NAME.include?(n.name) && (a = n.arguments&.arguments&.first) && !a.is_a?(Prism::SymbolNode) && !a.is_a?(Prism::StringNode)
            own ? tops.each_key { |f| called(place(n), f, names, edges) } : names += tops.keys
          end
        when Prism::SymbolNode
          f = n.unescaped.to_sym
          named(n, f, names, edges) if tops[f]
        when Prism::StringNode
          f = n.unescaped.to_sym if strings && n.unescaped.valid_encoding?
          named(n, f, names, edges) if f && tops[f]
        when Prism::SuperNode, Prism::ForwardingSuperNode
          d = enclosing(n, Prism::DefNode)
          names << d.name if d && tops[d.name]
        end
      end
      @tainted = {}
      until names.empty?
        f = names.pop
        next if @tainted[f]

        @tainted[f] = true
        names += edges[f]
      end
      @tainted
    end

    # クラスの中の呼び出しが、そのクラスの本体に書いた def を呼ぶか
    def own_method?(n)
      outs = [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode]
      return false unless (at = enclosing(n, *outs))

      d, k = at.is_a?(Prism::DefNode) ? [at, enclosing(at, *outs, Prism::BlockNode, Prism::LambdaNode)] : [nil, at]
      return false unless (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.body.is_a?(Prism::StatementsNode)
      b = enclosing(n, Prism::BlockNode, Prism::LambdaNode, *outs)
      b = enclosing(b, Prism::BlockNode, Prism::LambdaNode, *outs) while (b.is_a?(Prism::BlockNode) || b.is_a?(Prism::LambdaNode)) && block_place(b).nil?
      return false unless b.equal?(at)

      # クラスの本体の文は、def より前に動くかもしれない。ほかの文が d を呼ぶ前に、同じ名前の def が済んでいるものだけ
      return false if d.nil?

      before = k.body.body.take_while { |x| !(x.is_a?(Prism::DefNode) && x.name == n.name && x.receiver.class == d.receiver.class) }
      before.size < k.body.body.size && before.all? { |x| x.is_a?(Prism::DefNode) || declares?(x) }
    end

    # `attr_reader :a`・`include M`・`K = 1` のように、このファイルのメソッドを呼ばない文か
    def declares?(x)
      return x.value.is_a?(Prism::IntegerNode) || x.value.is_a?(Prism::StringNode) || x.value.is_a?(Prism::SymbolNode) if x.is_a?(Prism::ConstantWriteNode)

      x.is_a?(Prism::CallNode) && x.receiver.nil? && x.block.nil? && %i[attr_reader attr_writer attr_accessor include private public protected].include?(x.name) &&
        (x.arguments&.arguments || []).all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::ConstantReadNode) }
    end

    def called(at, f, names, edges)
      case at
      when :main then nil
      when Prism::DefNode then edges[at.name] << f
      else names << f
      end
    end

    # 名前を値にしたところ。`method(:f)`・`send(:f)` のほかは、どこで呼ばれるかわからない
    def named(n, f, names, edges)
      c = @parent[@parent[n]]
      return called(place(c), f, names, edges) if c.is_a?(Prism::CallNode) && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && (BY_NAME.include?(c.name) || c.name == :private) && @parent[n].equal?(c.arguments)
      return if @parent[n].is_a?(Prism::AssocNode) && @parent[n].key.equal?(n)

      names << f
    end
  end

  # main の `@x` は、ほかから見えなければグローバル変数と同じ。
  #
  #   @log = []                      $__sr_iv_log = []
  #   def note(s) = @log << s        def note(s) = $__sr_iv_log << s
  #
  # `@x` ごとに、そこの self が main か、main でないかを文面から決める。どちらとも言えない `@x` が1つでもあれば、ファイルを変えない。
  class MainIvarPass < Pass
    include SelfPlace

    IVARS = [Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableTargetNode, Prism::InstanceVariableOperatorWriteNode,
             Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode].freeze

    # 文面に見えないところで main の `@x` や self が変わるもの
    HIDDEN = %i[eval binding refine using global_variables TOPLEVEL_BINDING ObjectSpace].freeze

    # オブジェクトの `@x` を、オブジェクトの外から読み書きするか、self を替えるもの
    REFLECTION = /\b(?:instance_variables?|instance_variable_\w+|instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec|dup|clone|extend|singleton_class|define_singleton_method|Marshal|freeze|frozen\?)(?!\w)/n

    # 受け手なしで書くと、main が値になるか、main に働くもの
    MAIN_VALUES = %i[tap then yield_self itself dup clone extend singleton_class freeze frozen? instance_variables instance_variable_get instance_variable_set
                     instance_variable_defined? remove_instance_variable instance_eval instance_exec define_singleton_method].freeze

    # main も持つメソッドを定義するクラスとモジュール
    ROOTS = %i[Object Kernel BasicObject].freeze

    private

    def plan
      ivars = @nodes.of(*IVARS)
      return if ivars.none? { |n| enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? }
      return if @nodes.of(Prism::CallNode, Prism::ConstantReadNode).any? { |n| (n.is_a?(Prism::CallNode) || n.is_a?(Prism::ConstantReadNode)) && HIDDEN.include?(n.name) }
      return if roots_opened? || (code.match?(REFLECTION) && main_seen?)

      mains = ivars.select { |n| main?(n) }
      return if mains.empty? || @nodes.grep(Prism::DefinedNode).any? { |d| descendants(d).any? { |x| mains.any? { _1.equal?(x) } } }

      mains.each { |n| @edits[n] = -> { "$#{PREFIX}iv_#{n.name.to_s.delete_prefix("@")}".b + render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes) } }
    end

    # Object などに足したメソッドが、main の `@x` を使うかもしれないか
    def roots_opened?
      @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::CallNode).any? do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          ROOTS.include?(last_name(n.constant_path)) && descendants(n).any? { |x| IVARS.any? { x.is_a?(_1) } || (x.is_a?(Prism::CallNode) && x.name.start_with?("attr")) }
        when Prism::CallNode
          (ROOTS.include?(last_name(n.receiver)) && (REBINDING + BY_NAME + %i[include prepend attr_accessor attr_reader attr_writer]).include?(n.name)) ||
            (n.receiver.nil? && %i[include extend prepend].include?(n.name) && place(n) != :other && @nodes.grep(Prism::ModuleNode).any? { |m| descendants(m).any? { |x| IVARS.any? { x.is_a?(_1) } || (x.is_a?(Prism::CallNode) && x.name.start_with?("attr")) } })
        end
      end
    end

    # main が値になって、ほかへ渡るかもしれないか
    def main_seen?
      @nodes.any? do |n|
        next false if n.is_a?(Prism::SelfNode) && @parent[n].is_a?(Prism::DefNode)
        next false unless n.is_a?(Prism::SelfNode) || (n.is_a?(Prism::CallNode) && (n.name == :receiver || (n.receiver.nil? && MAIN_VALUES.include?(n.name))))

        n.is_a?(Prism::CallNode) && n.name == :receiver || place(n) != :other
      end
    end

    # n の self が main か。決められなければ諦める
    def main?(n)
      case (at = place(n))
      when :main then true
      when :other then false
      when Prism::DefNode then tainted[at.name] ? raise(GiveUp) : true
      else raise GiveUp
      end
    end
  end
end
