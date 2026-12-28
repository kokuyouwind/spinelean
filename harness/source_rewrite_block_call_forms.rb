# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # ブロックを渡す組み込みのメソッドの、小さな書き方（docs/decisions/2026-12-29-block-shapes.md）
  #
  #   xs.map!.with_index(1) { |x, i| … }    (t = xs; n = 0; t.map! { |x| i = (n += 1); … })
  #   xs.map!.each { |x| … }                xs.map! { |x| … }
  #   x.tap(1) { |y| … }                    (x; 1; raise(ArgumentError, "wrong number of arguments (given 1, expected 0)"))
  #   f(&proc { … }.itself)                 f(&proc { … })
  #   K.new(a:)                             K.new(a: a)
  class BlockCallFormPass < Pass
    include MethodTable

    # 受け手が Array か Set に決まり、ブロックに要素を1つずつ渡すもの（Hash はキーと値の2つを渡す）
    ONE_VALUE = %i[map! collect! sort_by!].freeze
    BANGS = [*ONE_VALUE, :select!, :filter!, :reject!, :keep_if, :delete_if, :transform_values, :transform_values!, :transform_keys].freeze

    private

    def plan
      @own = @nodes.grep(Prism::DefNode).map(&:name).uniq
      return if code.match?(/\b(?:define_method|alias|alias_method|refine|prepend|method_missing)\b/n)

      @nodes.each do |n|
        case n
        when Prism::CallNode then call(n)
        when Prism::ImplicitNode then shorthand(n)
        end
      end
    end

    def call(n)
      return if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n)

      case n.name
      when :each, :with_index, :each_with_index then bang(n)
      when :tap then tapped(n)
      when :itself
        r = n.receiver
        @edits[n] = -> { text(r) } if r.is_a?(Prism::CallNode) && r.receiver.nil? && %i[proc lambda].include?(r.name) && r.block.is_a?(Prism::BlockNode) && r.arguments.nil? && n.arguments.nil? && n.block.nil? && ([:itself, r.name] & @own).empty?
      end
    end

    # `xs.map!.each { … }` と `xs.map!.with_index { … }`
    def bang(n)
      r = n.receiver
      return unless r.is_a?(Prism::CallNode) && BANGS.include?(r.name) && r.receiver && r.arguments.nil? && r.block.nil? && !r.safe_navigation? && n.block.is_a?(Prism::BlockNode) && ([r.name, n.name] & @own).empty?
      return if @nodes.of(Prism::ClassNode).any? { |c| c.is_a?(Prism::ClassNode) && %i[Array Hash Set Enumerator Object Kernel].include?(c.name) }
      return (@edits[n] = -> { "#{text(r)} #{text(n.block)}" } if n.arguments.nil?) if n.name == :each

      return if core_defs?(%i[nil? is_a? + -])

      as = arguments(n)
      ps = n.block.parameters
      return unless ONE_VALUE.include?(r.name) && as.size <= (n.name == :with_index ? 1 : 0) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      return unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && ps.parameters && ps.parameters.compact_child_nodes == ps.parameters.requireds && ps.parameters.requireds.size == 2
      return unless n.block.body.nil? || n.block.body.is_a?(Prism::StatementsNode)

      x, i = ps.parameters.requireds
      # i への代入が、外の同じ名前の変数に届かないように、外にない名前だけ
      return unless i.is_a?(Prism::RequiredParameterNode) && @nodes.count { |v| v.respond_to?(:name) && v.name == i.name && v.class.name.match?(/LocalVariable\w*(?:Write|Target)|Parameter/) } == same_names(i.name)

      t, c = temp, temp
      from = as.empty? ? "0" : "((#{c} = #{text(as[0])}).nil? ? 0 : #{c}.is_a?(Integer) ? #{c} : #{PREFIX}out_of_model(\"with_index from a value that is not an Integer\"))"
      @edits[n] = lambda do
        body = n.block.body ? render(n.block.parameters.location.end_offset, n.block.closing_loc.start_offset, [n.block.body]) : ""
        "(#{t} = #{text(r.receiver)}; #{c} = #{from} - 1; #{t}.#{r.name} { |#{text(x)}| #{i.name} = (#{c} += 1);".b + body + "})".b
      end
    end

    # 名前 name の変数のうち、ブロックの引数の数。ほかの変数がなければ、全部の数と同じになる
    def same_names(name)
      @nodes.grep(Prism::RequiredParameterNode).count { |v| v.name == name && @parent[@parent[v]].is_a?(Prism::BlockParametersNode) }
    end

    # 引数をとらない tap に引数を渡す呼び出し
    def tapped(n)
      as = arguments(n)
      return if as.empty? || @own.include?(:tap) || @own.include?(:raise) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || n.block.is_a?(Prism::BlockArgumentNode)

      @edits[n] = -> { "(#{[n.receiver, *as].map { |a| text(a) }.join("; ")}; raise(ArgumentError, \"wrong number of arguments (given #{as.size}, expected 0)\")#{"\n" * n.block.slice.b.count("\n") if n.block})" }
    end

    def shorthand(n)
      v = n.value
      return unless v.is_a?(Prism::LocalVariableReadNode) && @parent[@parent[n]].is_a?(Prism::KeywordHashNode)

      @edits[@parent[n]] = -> { "#{v.name}: #{v.name}" }
    end
  end
end
