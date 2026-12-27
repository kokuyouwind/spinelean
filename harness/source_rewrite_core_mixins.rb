# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

module SourceRewrite
  # 開いた組み込みのクラスに include したモジュールのメソッドを、そのクラスの本体に写す（docs/decisions/2026-12-27-core-reopen-forms.md）。
  #
  #   class String; include TagFmt; end          class String; def tagged = …; end
  #
  # CorePass（source_rewrite_core.rb）は、1度だけ include するモジュールなら本体ごと外して読む。ここで写すのは、このファイルのクラスにも
  # include するモジュールと、Class・Module に include するもの。
  class CoreMixinPass < Pass
    include OneLine

    # include したモジュールが見えるもの
    SEEN = /\b(?:ancestors|included_modules|include\?|instance_method|instance_methods|public_instance_methods|method|owner|super_method|included|append_features|extended|prepended|prepend|extend|refine|using|undef|undef_method|remove_method|define_method|alias_method|module_function|private|protected|private_constant|const_get|constants|class_eval|module_eval|class_exec|module_exec|instance_eval|instance_exec|eval|__method__|caller|class_variable_get)(?!\w)/n

    private

    def plan
      mixes = @root.statements.body.select { |n| n.is_a?(Prism::ClassNode) && core_class?(n) && n.body.is_a?(Prism::StatementsNode) }.flat_map do |k|
        k.body.body.select { |s| s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil? && s.block.nil? }.map { |s| [k, s] }
      end
      return if mixes.empty? || code.match?(SEEN)

      mixes.each { |k, s| copy(k, s, mixes) }
    end

    def core_class?(n) = n.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name) && Object.const_defined?(n.name)

    def copy(k, s, mixes)
      as = s.arguments&.arguments || []
      return unless as.size == 1 && as[0].is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(as[0].name)

      name = as[0].name
      found = @nodes.grep(Prism::ModuleNode).select { |m| m.name == name }
      m = found[0]
      uses = @nodes.grep(Prism::ConstantReadNode).select { |c| c.name == name && !c.equal?(m&.constant_path) }
      return unless found.size == 1 && @parent[@parent[m]].is_a?(Prism::ProgramNode) && m.location.start_offset < k.location.start_offset && uses.all? { |c| included?(c) }
      return if uses.size == 1 && !%i[Class Module].include?(k.name) || mixes.any? { |other, o| other.name != k.name && related?(other.name, k.name) && o.arguments&.arguments.to_a.any? { |a| a.respond_to?(:name) && a.name == name } }

      defs = m.body.is_a?(Prism::StatementsNode) ? m.body.body : []
      own = @nodes.grep(Prism::ClassNode).select { |c| c.name == k.name }.flat_map { |c| descendants(c).grep(Prism::DefNode) }.map(&:name)
      return unless defs.any? && defs.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && !shadowed?(Object.const_get(k.name), d.name) && !own.include?(d.name) && plain_body?(d) }

      lines = defs.map { |d| one_line(d) }
      return if lines.any?(&:nil?)

      @edits[s] = -> { lines.join("; ".b) }
      # ほかに使わなければ、モジュールは空にしない（値として出てこないので、残っても結果は変わらない）
    end

    # 一方がもう一方の上にあれば、include の順でメソッドの並びが変わる
    def related?(a, b)
      x, y = [a, b].map { |c| Object.const_get(c) }
      x <= y || y <= x
    end

    def included?(c)
      s = @parent[@parent[c]]
      s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil?
    end

    # クラスが先に持つメソッドは、include しても変わらない
    def shadowed?(k, name) = k.method_defined?(name) || k.private_method_defined?(name)

    # 写しても、名前の引き方が変わらない本体か
    def plain_body?(d)
      descendants(d).drop(1).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.is_a?(Prism::DefNode) || x.is_a?(Prism::DefinedNode) || x.class.name.include?("ClassVariable") || (x.is_a?(Prism::ConstantReadNode) && inner_constant?(d, x.name)) }
    end

    def inner_constant?(d, name)
      m = enclosing(d, Prism::ModuleNode)
      descendants(m).any? { |x| x.respond_to?(:name) && x.name == name && (x.is_a?(Prism::ConstantWriteNode) || x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) }
    end
  end
end
