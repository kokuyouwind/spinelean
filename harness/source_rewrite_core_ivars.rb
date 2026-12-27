# frozen_string_literal: true

module SourceRewrite
  # 開いた組み込みのクラスの本体の、インスタンス変数（docs/decisions/2026-12-25-range-walk.md）。
  # CorePass（source_rewrite_core.rb）の一部で、そのメソッドを使う。
  #
  #   class Object; def label = @label; end      def __sr_Object_label(__sr_self) = __sr_iv_label(__sr_self)
  #   class Tag; …; end                          class Tag; def __sr_get_label = @label; …; end
  #
  # Object・Kernel のメソッドの self は、このファイルのクラスのオブジェクトなら、そのクラスに足した読み書きのメソッドを通す。
  # Array・Hash・String のメソッドの self は、継承したクラス（source_rewrite_core_subclass.rb）と同じ表に、値ごとに持つ。
  module CoreIvars
    GET = "#{PREFIX}get_".freeze
    SET = "#{PREFIX}set_".freeze
    SLOT = "#{PREFIX}iv_".freeze
    # 値がいつも凍結しているクラス
    FROZEN = %w[Integer Float Symbol NilClass TrueClass FalseClass Range Rational Complex].freeze
    # インスタンス変数や値の写しを、文面に出ない形で見るもの
    UNSEEN = /\b(?:instance_variable\w*|Marshal|clone|freeze|extend|singleton_class|define_method|instance_eval|instance_exec|class_eval)\b/n
    # インスタンス変数を写した新しい値を返すもの（COPIERS は、dup のほかは Hash だけ。`**h` を受けた `**o` も写しを持つ）
    COPYING = /\*\*(?![\d ])/n
    COPIERS = %i[merge compact dup].freeze
    KEPT = { merge: "#{PREFIX}ivars_kept", compact: "#{PREFIX}ivars_kept", dup: "#{PREFIX}ivars_dup" }.freeze

    private

    # 値を写す組み込みの呼び出しに、インスタンス変数も写させる
    def copy_calls
      return if @copy_calls

      @copy_calls = true
      raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |s| COPIERS.include?(s.unescaped.b.to_sym) } || @nodes.grep(Prism::DefNode).any? { |d| COPIERS.include?(d.name) && !@opens.include?(owner_class(d)) }

      @nodes.grep(Prism::CallNode).each do |n|
        next unless COPIERS.include?(n.name) && !@groups.key?(n.name)
        raise GiveUp if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n) || @edits[n]

        t = temp
        after = n.call_operator_loc.start_offset
        @edits[n] = -> { "(#{t} = #{text(n.receiver)}; #{KEPT[n.name]}(#{t}, #{t}".b + render(after, n.location.end_offset, [n.arguments, n.block].compact) + "))".b }
      end
    end

    # 写しを返す組み込みのメソッドを、足したメソッドと呼び分ける枝の文面
    def kept_copy(r, name, copy) = @copy_calls && COPIERS.include?(name) ? "#{KEPT[name]}(#{r}, #{copy})" : copy

    def copy_helpers
      return [] unless @copy_calls

      kept = ->(ks) { "(#{ks.map { |k| "r.is_a?(#{k})" }.join(" || ")}) && !c.equal?(r) ? #{PREFIX}ivars_to(r, c) : c" }
      ["def #{KEPT[:merge]}(r, c) = #{kept[%w[Hash]]}", "def #{KEPT[:dup]}(r, c) = #{kept[%w[Array Hash String]]}"]
    end

    def object_ivar(m, x)
      # `defined?(@x)` の中は書き換えが残らない
      raise GiveUp if @subs.any? || enclosing(x, Prism::DefinedNode)

      @ivar_kinds ||= {}
      kind = %i[Object Kernel].include?(m.klass) ? :object : (%i[Array Hash String Random].include?(m.klass) ? :table : raise(GiveUp))
      @ivar_kinds[kind] = true
      raise GiveUp if @ivar_kinds.size > 1
      raise GiveUp if m.klass == :Hash && code.match?(COPYING)
      copy_calls if kind == :table

      name = x.name.to_s.delete_prefix("@")
      kind == :object ? object_slot(name) : (@uses_ivars = true)
      raise GiveUp if kind == :table ? code.match?(UNSEEN) : code.match?(/\b(?:extend|define_method|instance_eval|instance_exec|class_eval)\b/n)

      read = kind == :object ? "#{SLOT}#{name}(#{CorePass::SELF})" : "#{CoreSubclass::IVARS}(#{CorePass::SELF})[:#{name}]"
      write = ->(v) { kind == :object ? "#{SLOT}#{name}_set(#{CorePass::SELF}, #{v})" : m.klass == :String ? "(#{CorePass::SELF}.frozen? ? #{PREFIX}out_of_model(\"an instance variable of a frozen String\") : (#{read} = #{v}))" : "(#{read} = #{v})" }
      case x
      when Prism::InstanceVariableReadNode then @edits[x] = -> { read }
      when Prism::InstanceVariableWriteNode then @edits[x] = -> { write[argument_text(x.value)].b }
      when Prism::InstanceVariableOrWriteNode then @edits[x] = -> { "(#{read} || #{write[argument_text(x.value)]})".b }
      when Prism::InstanceVariableAndWriteNode then @edits[x] = -> { "(#{read} && #{write[argument_text(x.value)]})".b }
      when Prism::InstanceVariableOperatorWriteNode then @edits[x] = -> { write["#{read} #{x.binary_operator} (#{text(x.value)})"].b }
      when Prism::InstanceVariableTargetNode then rescued_into(x, write)
      else raise GiveUp
      end
    end

    # `rescue => @e` は、変数で受けてから入れる
    def rescued_into(x, write)
      r = @parent[x]
      raise GiveUp unless r.is_a?(Prism::RescueNode) && r.reference.equal?(x) && r.statements

      t = temp
      @edits[x] = -> { t }
      first = r.statements.body.first
      raise GiveUp if @edits.key?(first)

      @edits[first] = -> { "(#{write[t]}; #{inner(first)})".b }
    end

    # self になりうる、このファイルのクラスに、読み書きのメソッドを足す
    def object_slot(name)
      @object_slots ||= {}
      return if @object_slots.key?(name)

      uses = @nodes.select { |n| n.class.name.include?("InstanceVariable") && n.name.to_s == "@#{name}" }
      classes = object_classes
      # クラスそのものや、トップレベルの self が持つ値は、ここでは見分けない
      raise GiveUp unless uses.all? do |u|
        d = enclosing(u, Prism::DefNode, Prism::SingletonClassNode)
        k = enclosing(u, Prism::ClassNode, Prism::ModuleNode)
        d.is_a?(Prism::DefNode) && d.receiver.nil? && (@opens.include?(k) || classes.include?(k)) && inside_node?(d, k)
      end
      @object_slots[name] = classes
    end

    # 親のない、このファイルのクラス
    def object_classes
      own = @nodes.grep(Prism::ClassNode).select { |c| !@opens.include?(c) }
      raise GiveUp if @nodes.any?(Prism::SingletonClassNode) || own.any? { |c| !c.constant_path.is_a?(Prism::ConstantReadNode) || CORE_NAMES.include?(c.name) || (c.superclass && own.none? { |o| o.name == (c.superclass.is_a?(Prism::ConstantReadNode) ? c.superclass.name : nil) }) }

      own
    end

    def inside_node?(n, k) = n.location.start_offset >= k.location.start_offset && n.location.end_offset <= k.location.end_offset

    def object_ivar_helpers
      return [] unless @object_slots

      roots = object_classes.select { |c| c.superclass.nil? }.uniq(&:name)
      roots.each do |c|
        text = @object_slots.keys.map { |v| "def #{GET}#{v} = @#{v}; def #{SET}#{v}(v) = (@#{v} = v)" }.join("; ")
        @edits[c.constant_path] = -> { "#{c.name}; #{text};" }
      end
      frozen = FROZEN.map { |k| "r.is_a?(#{k})" }.join(" || ")
      @object_slots.keys.flat_map do |v|
        ["def #{SLOT}#{v}(r) = r.respond_to?(:#{GET}#{v}) ? r.#{GET}#{v} : nil",
         "def #{SLOT}#{v}_set(r, v) = r.respond_to?(:#{SET}#{v}) ? r.#{SET}#{v}(v) : (#{frozen}) ? raise(FrozenError, \"can't modify frozen \#{r.class}: \#{r.inspect}\") : #{PREFIX}out_of_model(\"an instance variable of a built-in value\")"]
      end
    end
  end
end
