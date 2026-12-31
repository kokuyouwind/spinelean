# frozen_string_literal: true

require_relative "source_rewrite_copies"

module SourceRewrite
  # ふつうのクラスが自分で定義する `freeze`・`frozen?`（docs/decisions/2027-01-01-argument-rest-stops.md）。意味論の `x.freeze` は、いつも組み込みの freeze。
  #
  #   class C                                    class C
  #     def freeze = (@a.freeze; super)            def __sr_own_freeze = (@a.freeze; freeze)
  #   end                                        end
  #   x.freeze                                   __sr_freeze_of(x)     # C のオブジェクトなら __sr_own_freeze、ほかは組み込みの freeze
  class OwnFreezePass < Pass
    include MethodTable
    include Prelude

    OWN = { freeze: "#{PREFIX}own_freeze", frozen?: "#{PREFIX}own_frozen?" }.freeze
    OF = { freeze: "#{PREFIX}freeze_of", frozen?: "#{PREFIX}frozen_of" }.freeze
    EACH = %i[each reverse_each each_value map collect flat_map filter_map all? any? none?].freeze
    # 付け替えた名前が見えるか、名前の値から呼びうるもの
    SEEN = /\b(?:extend|prepend|singleton_class|instance_variables|instance_eval|class_eval|instance_exec|class_exec|Module\.new|Class\.new|refine|undef|undef_method|remove_method|alias|alias_method|private|protected|method_missing|respond_to_missing\?|def respond_to\?|methods|instance_methods|method_defined\?|__method__|caller|backtrace|SimpleDelegator|DelegateClass|Marshal|Ractor|BasicObject)(?!\w)|class\s*<</n

    private

    def plan
      @own = @nodes.grep(Prism::DefNode).select { |d| OWN.key?(d.name) }
      return if @own.empty? || helpers_redefined?
      raise GiveUp if code.match?(SEEN) || @own.any? { |d| !plain_def?(d) } || @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| OWN.key?(n.unescaped.to_sym) && !@parent[n].is_a?(Prism::BlockArgumentNode) }
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| space?(n) && CORE_NAMES.include?(n.name) }

      @own.each { |d| rename(d) }
      calls = @nodes.grep(Prism::CallNode).select { |n| @own.any? { |d| d.name == n.name } && !literal?(n.receiver) }
      calls.each { |n| call(n) }
      symbols = @nodes.grep(Prism::BlockArgumentNode).select { |n| n.expression.is_a?(Prism::SymbolNode) && @own.any? { |d| d.name.to_s == n.expression.unescaped } }
      symbols.each { |n| symbol(n) }
      return if calls.empty? && symbols.empty?

      prepend_definitions { @own.map(&:name).uniq.map { |m| "def #{OF[m]}(x) = x.respond_to?(:#{OWN[m]}) ? x.#{OWN[m]} : x.#{m}; " }.join }
    end

    def owner(d) = @parent[@parent[d]]

    # 上のクラスが全部このファイルにある、トップレベルのクラスの、引数のない def か
    def plain_def?(d)
      c = owner(d)
      d.receiver.nil? && d.parameters.nil? && c.is_a?(Prism::ClassNode) && top?(c) && spaces[c.name] && !heredocs_in?(d) &&
        ups(c.name).all? { |u| spaces[u] || %i[Object Comparable Enumerable].include?(u) } && spaces[c.name].all?(Prism::ClassNode)
    end

    # 組み込みのクラスの値だと、書き方からわかる受け手
    def literal?(r) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::SymbolNode, Prism::RegularExpressionNode, Prism::ConstantReadNode].any? { r.is_a?(_1) } && !(r.is_a?(Prism::ConstantReadNode) && !spaces[r.name])

    def rename(d)
      inherits = ups(owner(d).name).any? { |u| (spaces[u] || []).any? { |c| body_of(c).any? { |x| x.is_a?(Prism::DefNode) && x.name == d.name && x.receiver.nil? } } }
      descendants(d).each do |s|
        next unless s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode)
        raise GiveUp if s.block || (s.is_a?(Prism::SuperNode) && s.arguments) || !enclosing(s, Prism::DefNode).equal?(d)

        @edits[s] = -> { d.name.to_s } unless inherits
      end
      at = d.name_loc
      @edits[d] = -> { "#{render(d.location.start_offset, at.start_offset, [])}#{OWN[d.name]}#{render(at.end_offset, d.location.end_offset, d.compact_child_nodes)}".b }
    end

    # `xs.each(&:freeze)`。値を1つずつ渡すものだけ
    def symbol(n)
      c = @parent[n]
      # 自作の each は、値を2つ以上渡しうる
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :each }
      raise GiveUp unless c.is_a?(Prism::CallNode) && c.arguments.nil? && c.receiver && !c.safe_navigation? && EACH.include?(c.name) && !heredocs_in?(c)

      v = temp
      @edits[c] = -> { "#{text(c.receiver)}.#{c.name} { |#{v}| #{OF[n.expression.unescaped.to_sym]}(#{v}) }" }
    end

    def call(n)
      raise GiveUp if n.arguments || n.block || n.safe_navigation? || heredocs_in?(n)

      @edits[n] = -> { "#{OF[n.name]}(#{n.receiver ? text(n.receiver) : "self"})" }
    end
  end
end
