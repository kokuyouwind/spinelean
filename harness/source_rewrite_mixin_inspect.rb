# frozen_string_literal: true

module SourceRewrite
  # モジュールに書いた `inspect`（docs/decisions/2026-12-24-implicit-conversions-2.md）。
  #
  # 意味論の `p` は、オブジェクトのクラスが定義した inspect を呼び、include したモジュールの inspect は読まない。モジュールの def の名前を変え、
  # include したクラスのそれぞれに、それを呼ぶ inspect を置く。
  #
  #   module M; def inspect = "m"; end     module M; def __sr_inspect_M = "m"; end
  #   class C; include M; end              class C; include M; def inspect = __sr_inspect_M; end
  class MixinInspectPass < Pass
    REFLECTION = /\b(?:instance_methods?|public_methods?|method_defined\?|methods|method|owner|define_method|undef|undef_method|remove_method|prepend|refine|extend|extended|included|
                       module_function|class_eval|module_eval|class_exec|eval|ObjectSpace|alias|alias_method|Struct|Data)(?!\w)/xn

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { |n| n.name == :inspect && enclosing(n, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode) }
      return if defs.empty? || code.match?(REFLECTION)

      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name.start_with?("attr") && n.arguments&.slice&.match?(/\binspect\b/) }

      mods = defs.to_h { |d| [module_of(d), d] }
      return unless mods.size == defs.size

      @nodes.grep(Prism::ModuleNode).each { |m| raise GiveUp if mods.none? { |k, _| k.equal?(m) } && mods.any? { |k, _| k.name == m.name } }
      names = mods.keys.map(&:name)
      added = {}.compare_by_identity
      # モジュールの名前は、クラスの本体の `include M` と `is_a?(M)` だけに使う
      @nodes.grep(Prism::ConstantReadNode).each do |n|
        next unless n.is_a?(Prism::ConstantReadNode) && names.include?(n.name) && mods.none? { |k, _| k.constant_path.equal?(n) }

        call = @parent[@parent[n]]
        next if call.is_a?(Prism::CallNode) && %i[is_a? kind_of?].include?(call.name)
        raise GiveUp unless call.is_a?(Prism::CallNode) && call.name == :include && call.receiver.nil? && call.arguments.arguments.size == 1

        c = @parent[@parent[call]]
        raise GiveUp unless c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode) && !added.key?(c)

        added[c] = [call, n.name]
      end
      defs.each { |d| at = d.name_loc; @edits[d] = -> { "#{render(d.location.start_offset, at.start_offset, [])}#{name(module_of(d).name)}#{render(at.end_offset, d.location.end_offset, d.compact_child_nodes)}".b } }
      # 自分の inspect の super は、モジュールの inspect を呼ぶ
      raise GiveUp if added.any? { |c, _| own_defs(c).any? { |d| [c, d].any? { |k| descendants(k).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } } } }
      added.each { |c, (call, m)| @edits[call] = -> { "#{inner(call)}; def inspect#{mods.any? { |k, d| k.name == m && d.parameters } ? "(*a) = #{name(m)}(*a)" : " = #{name(m)}"}" } unless own?(c) || above(c).any? { |k| added.key?(k) && added[k][1] == m } }
    rescue GiveUp
      @edits.clear
    end

    def name(mod) = "#{PREFIX}inspect_#{mod}"

    def module_of(d)
      m = @parent[@parent[d]]
      ok = m.is_a?(Prism::ModuleNode) && m.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(m.name) && @parent[@parent[m]].is_a?(Prism::ProgramNode)
      raise GiveUp unless ok && d.receiver.nil? && omittable?(d.parameters) && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

      m
    end

    # 引数がないか、`inspect(depth = 1)` のように、省ける値の引数だけか。渡されたものは、そのままモジュールの inspect に渡す
    def omittable?(ps) = ps.nil? || ps.compact_child_nodes.all? { |x| x.is_a?(Prism::OptionalParameterNode) }

    # c が継承するこのファイルのクラス。上のクラスがもう include したモジュールの include は、何もしない
    def above(c)
      ups = @nodes.grep(Prism::ClassNode).select { |k| c.superclass.is_a?(Prism::ConstantReadNode) && k.name == c.superclass.name && !k.equal?(c) }
      ups + ups.flat_map { above(_1) }
    end

    # include したときに、自分の inspect をもう持つクラスか。後で開き直して足す inspect は、ここに置くものを上書きするので数えない
    def own?(c)
      own_defs(c).any? { |d| !(@parent[@parent[d]].is_a?(Prism::ClassNode) && d.location.start_offset > c.location.end_offset) }
    end

    # c と同じクラスの本体（開き直したものも）に書いた inspect
    def own_defs(c)
      @nodes.grep(Prism::DefNode).select do |d|
        d.name == :inspect && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).then { |k| k.is_a?(Prism::ClassNode) && k.name == c.name }
      end
    end
  end
end
