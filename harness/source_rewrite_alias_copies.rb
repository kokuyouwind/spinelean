# frozen_string_literal: true

require_relative "core_methods"

module SourceRewrite
  # 組み込みのメソッドと同じ名前を付ける alias を、中身を写した def にする（docs/decisions/2026-12-25-hidden-mistakes.md）。
  #
  #   def f(x) = …; alias method f          def f(x) = …; def method(x) = …
  #
  # 後の段の多くは、組み込みの `x.method(:f)` などを書き換えてよいかを、同じ名前の def があるかで決める。alias の名前は見落としやすいので、
  # 先に def にそろえる。
  class AliasCopyPass < Pass
    NAMES = (CoreMethods::OBJECT + CoreMethods::SELF_CLASSES.values.flatten + %w[with synchronize class_eval module_eval class_exec]).to_h { [_1, true] }.freeze
    # 別の名前のメソッドだとわかる使い方と、alias との並びで意味が変わる宣言
    SHOWN = /\b(?:__method__|__callee__|super|original_name|source_location|backtrace|caller|instance_method|public_instance_method|method_added|undef|undef_method|remove_method|super_method|private|protected|public|module_function)\b/n

    private

    def plan
      return if code.match?(SHOWN)

      @nodes.each do |n|
        new, old = pair(n)
        next unless new && NAMES.key?(new) && (body = @parent[n]).is_a?(Prism::StatementsNode) && space?(@parent[body])

        at = body.body.index { _1.equal?(n) }
        d = body.body.first(at).reverse.find { |s| s.is_a?(Prism::DefNode) && s.receiver.nil? && s.name.to_s == old }
        next if d.nil? || body.body.first(at).any? { |s| !plain?(s) } || heredocs_in?(d) || new.match?(/\W\z/) != old.match?(/\W\z/)

        @edits[n] = -> { "def #{new}".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) }
      end
    end

    def space?(n) = n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::SingletonClassNode)

    # old の def を別のものに変えない文か
    def plain?(s) = s.is_a?(Prism::DefNode) || s.is_a?(Prism::AliasMethodNode) || s.is_a?(Prism::ConstantWriteNode) || s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[attr_reader attr_writer attr_accessor include extend alias_method].include?(s.name)

    def pair(n)
      names = case n
              when Prism::AliasMethodNode then [n.new_name, n.old_name]
              when Prism::CallNode then n.name == :alias_method && n.receiver.nil? && n.block.nil? ? n.arguments&.arguments : nil
              end
      names.map(&:unescaped) if names&.size == 2 && names.all? { |x| x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) }
    end
  end
end
