# frozen_string_literal: true

module SourceRewrite
  # `Array`・`Hash`・`String` を継承したクラスを探す
  module CoreChildren
    private

    def core_children? = @nodes.grep(Prism::ClassNode).any? { |c| core_child?(c) }

    def core_child?(c, bases = %i[Array Hash String])
      return false unless c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode)

      bases.include?(c.superclass.name) || @nodes.grep(Prism::ClassNode).any? { |k| k.name == c.superclass.name && !k.equal?(c) && k.location.start_offset < c.location.start_offset && core_child?(k, bases) }
    end
  end

  # 組み込みのクラスに足したメソッドを、名前を書いて送る呼び出しを、ふつうの呼び出しにする（docs/decisions/2026-12-27-core-reopen-forms.md）。
  #
  #   class Object; def twice = yield(self); end
  #   x.public_send(:twice) { |v| p v }          x.twice() { |v| p v }
  #
  # `send` は private のメソッドも呼ぶので、足した名前を private にしたり、トップレベルで定義したりしているファイルは元のまま残す。
  class LiteralSendPass < Pass
    include CoreChildren

    SENDS = %i[send __send__ public_send].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| SENDS.include?(n.name) && n.receiver && n.arguments && name_literal?(n.arguments.arguments[0]) }
      return if calls.empty?

      added = opened_names
      return if added.empty? || code.match?(/\b(?:private|protected|private_class_method|module_function|method_missing|undef|undef_method|remove_method)\b/n) || (method_names & SENDS).any?

      calls.each { |n| direct(n, added) }
    end

    # 開いた組み込みのクラスか、それを継承したクラスの本体で定義した名前。値が決まった代入のメソッドは attr_writer のものだけ
    def opened_names
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(c.name) || core_child?(c)) }.flat_map do |c|
        (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).flat_map do |d|
          next [d.name] if d.is_a?(Prism::DefNode) && d.receiver.nil?
          next [] unless d.is_a?(Prism::CallNode) && d.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(d.name)

          names = (d.arguments&.arguments || []).select { |a| name_literal?(a) }.map(&:unescaped)
          (d.name == :attr_writer ? [] : names.map(&:to_sym)) + (d.name == :attr_reader ? [] : names.map { :"#{_1}=" })
        end
      end.uniq
    end

    def direct(n, added)
      name = n.arguments.arguments[0].unescaped
      as = n.arguments.arguments.drop(1)
      # `format` など、組み込みの private なメソッドの名前は、足したクラスのほかの値では、send からしか呼べない
      return if Object.private_method_defined?(name)
      return unless (added.include?(name.to_sym) || core_children? && [String, Array, Hash].any? { |k| k.method_defined?(name) }) && name.match?(/\A[a-z_]\w*[?!=]?\z/) && !heredocs_in?(n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == name.to_sym && (d.receiver || (name.end_with?("=") || enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil?)) }
      return if name.end_with?("=") && (as.size != 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || n.block || n.safe_navigation?)

      @edits[n] = lambda do
        head = "#{text(n.receiver)}#{n.call_operator}"
        next "(#{head}#{name} #{text(as[0])})".b if name.end_with?("=")

        block = n.block.is_a?(Prism::BlockArgumentNode) ? text(n.block) : nil
        "#{head}#{name}(#{[*as.map { text(_1) }, *block].join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}".b
      end
    end
  end
end
