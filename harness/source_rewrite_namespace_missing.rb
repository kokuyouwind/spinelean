# frozen_string_literal: true

module SourceRewrite
  # NamespacePass の定数の表から、どこにもない定数の読み出しと、`defined?(M::C)` の答えを決める（docs/decisions/2026-12-28-namespace-stops.md）。
  #
  #   class A::B; def f = LIMIT; end     def f = raise(NameError, "uninitialized constant A::B::LIMIT")
  #   defined?(M::C)                     "constant".freeze
  #
  # NamespacePass に include する。定数がどこからも来ないと言い切れるときだけ答える。
  module NamespaceMissing
    private

    # `require` したライブラリの定数か。行き先が表になければ、囲むクラスの外に出しても同じものを指すので、書いたまま残す
    def library_const?(n)
      path = static_path(n)
      !path.nil? && !CORE_NAMES.include?(path[0]) && code.match?(MissingConstantPass::LOADS)
    end

    # n を読むと起きる NameError が言う、定数の名前。起きないか、言い切れなければ nil
    def missing_name(n, scopes)
      return if n.name.nil? || n.name.to_s.include?(PREFIX) || resolve(n, scopes)
      return bare_missing(n, scopes) if n.is_a?(Prism::ConstantReadNode) || n.parent.nil?
      return unless n.parent.is_a?(Prism::ConstantReadNode) || n.parent.is_a?(Prism::ConstantPathNode)

      up = target(n.parent, scopes, at: n)
      return (nowhere?(n.name) ? n.name.to_s : nil) if up.nil? && object?(n.parent)
      return missing_name(n.parent, scopes) || core_missing(n) if up.nil?

      up = aliased(up) || up
      "#{up.path.join("::")}::#{n.name}" if up.kind != :value && nowhere?(n.name)
    end

    def bare_missing(n, scopes)
      return unless nowhere?(n.name) && enclosing(n, Prism::SingletonClassNode).nil?

      [*(scopes.first if n.is_a?(Prism::ConstantReadNode)), n.name].join("::")
    end

    # `Process::Y`
    def core_missing(n)
      path = static_path(n.parent)
      return unless path && CORE_NAMES.include?(path[0]) && nowhere?(n.name)

      m = core_value(path)
      "#{m.name}::#{n.name}" if m.is_a?(Module) && (m.ancestors - Object.ancestors + [m]).none? { |k| k.const_defined?(n.name, false) }
    end

    # 組み込みのクラスにも、読み込むライブラリにも、行き先のわからない祖先にもない名前か
    def nowhere?(name)
      @certain = !code.match?(MissingConstantPass::LOADS) && !stray_mixins? && @linked.all? { |a, t| t || a.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(a.name) } if @certain.nil?
      @certain && !Object.const_defined?(name) && !CORE_NAMES.include?(name) && MissingConstantPass::CORE_INNER.fetch(name, []).none? { |k| code.match?(/\b#{k}\b/n) }
    end

    # どこにもない定数の読み出し n を、NameError を起こす式にする。したら true
    def missing_reference(n, scopes)
      name = missing_name(n, scopes) or return
      par = @parent[n]
      # `class C < Nope`・`rescue Nope`・`include Nope` は、起きた後の動きが式の置き換えでは書けない
      return if par.is_a?(Prism::ClassNode) || par.is_a?(Prism::RescueNode)
      return if par.is_a?(Prism::ArgumentsNode) && @parent[par].is_a?(Prism::CallNode) && %i[include extend prepend].include?(@parent[par].name)

      @raising ||= MissingConstantPass.new(@src.dup.force_encoding(@enc), @root, @counter, @tree)
      return unless @raising.raises_names?

      whole = @raising.whole(n)
      @edits[whole] = -> { "raise(NameError, \"uninitialized constant #{name}\")" }
      @counter.undefined&.push([n.location.start_line, n.name.to_s, "NameError"])
      true
    end

    # `defined?(M::C)`
    def defined_answers
      @nodes.of(Prism::DefinedNode).each do |d|
        v = d.value
        v = v.body.body[0] while v.is_a?(Prism::ParenthesesNode) && v.body.is_a?(Prism::StatementsNode) && v.body.body.size == 1
        next unless v.is_a?(Prism::ConstantReadNode) || v.is_a?(Prism::ConstantPathNode)

        found = defined_constant?(v, @scopes[v])
        @edits[d] = -> { found ? "(\"constant\".freeze)" : "(nil)" }
      end
    end

    def defined_constant?(n, scopes)
      e = resolve(n, scopes)
      raise GiveUp if unsettled?(n, scopes, e)

      if e
        # 途中の `Alias::` や、メソッドの中で読む名前は、もう定義してあるときだけ
        raise GiveUp if through_unmade_alias?(n, scopes) || !in_order?(n) && !settled?(e.node, n)

        return true
      end
      return true if static_path(n).then { |p| p && CORE_NAMES.include?(p[0]) && core_value(p) }

      missing_name(n, scopes) ? false : raise(GiveUp)
    end
  end
end
