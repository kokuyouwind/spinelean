# frozen_string_literal: true

require_relative "source_rewrite_params"

module SourceRewrite
  # 呼ぶところがどれもブロックを渡さないメソッドの `&b`（docs/decisions/2026-12-29-block-shapes.md）。b はいつも nil。
  #
  #   def self.f(x, &b) = g(x, &b)    def self.f(x) = (b = nil; g(x))
  #   C.f(1)                          C.f(1)
  #
  # `def f(...)` は `def f(*r)`（キーワードを渡すところがあれば `*r, **k` も）にする。`&b` をそのまま渡す呼び出しは、渡すほうの b も nil なら、ブロックを渡さない呼び出しと数える。
  class UnblockedPass < Pass
    # Ruby が暗黙に、ブロックを渡して（か、渡されたブロックごと）呼ぶメソッド
    IMPLICIT = %i[each method_missing respond_to_missing? to_proc].freeze
    # 名前をつかって、文面に見えない呼び出しをするもの
    INDIRECT = /\b(?:send|__send__|public_send|method|public_method|instance_method|public_instance_method|define_method|define_singleton_method|alias|alias_method|parameters|binding|\w*eval|eval|\w+_exec|to_enum|enum_for|method_missing|refine|Class\.new|Module\.new|local_variables|super_method|def_delegators?|def_instance_delegators?|delegate|prepended|curry)(?!\w)/n

    private

    def plan
      return if code.match?(INDIRECT)

      defs = @nodes.grep(Prism::DefNode).select { |d| removable?(d) }
      return if defs.empty?

      @free = defs.map(&:name).uniq - IMPLICIT - @nodes.grep(Prism::SymbolNode).map { |s| s.unescaped.to_sym }
      # `g(...)` は、ブロックもキーワードも渡しうる
      @calls = @nodes.of(Prism::CallNode, Prism::SuperNode, Prism::ForwardingSuperNode)
      nil while @calls.any? { |c| blocked?(c) && reached(c).any? { |m| @free.delete(m) } }
      free = defs.select { |d| @free.include?(d.name) }
      @plain = free.map(&:name).uniq
      nil while @calls.any? { |c| keyed?(c) && reached(c).any? { |m| @plain.delete(m) } }
      free.each { |d| all_passed?(d) ? spread(d) : remove(d) }
    end

    def all_passed?(d) = d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode)

    def passes_all?(c) = c.respond_to?(:arguments) && !c.arguments.nil? && c.arguments.arguments.last.is_a?(Prism::ForwardingArgumentsNode)

    # 呼び出し c が、nil でないブロックを渡しうるか
    def blocked?(c)
      return true if (c.is_a?(Prism::ForwardingSuperNode) || passes_all?(c)) && !@free.include?(enclosing(c, Prism::DefNode)&.name)

      !c.block.nil? && !none?(c)
    end

    # 呼び出し c が、キーワードを渡しうるか
    def keyed?(c)
      d = enclosing(c, Prism::DefNode)
      return d.nil? || (!d.parameters.nil? && !d.parameters.keywords.empty?) || (d.parameters&.keyword_rest && !(all_passed?(d) && @plain.include?(d.name))) if c.is_a?(Prism::ForwardingSuperNode)
      return true if passes_all?(c) && !@plain.include?(d&.name)

      c.arguments&.arguments&.any?(Prism::KeywordHashNode)
    end

    # `&b` を消せる def か
    def removable?(d)
      return !heredocs_in?(d.parameters) && descendants(d).none? { |n| n.is_a?(Prism::DefNode) && !n.equal?(d) } if all_passed?(d)

      b = d.parameters&.block
      return false unless b.is_a?(Prism::BlockParameterNode) && b.name && !heredocs_in?(d.parameters)

      descendants(d).none? { |n| n.is_a?(Prism::DefNode) && !n.equal?(d) } && uses(d).all? { |n| n.is_a?(Prism::LocalVariableReadNode) } && own_call_args(d).all? { |c| !heredocs_in?(c) && !c.is_a?(Prism::SuperNode) }
    end

    def uses(d) = d.body ? descendants(d.body).select { |n| n.respond_to?(:name) && n.name == d.parameters.block.name && n.class.name.include?("LocalVariable") } : []

    # d の b を `&b` で渡す呼び出し
    def own_call_args(d) = uses(d).filter_map { |u| @parent[@parent[u]] if @parent[u].is_a?(Prism::BlockArgumentNode) }

    # ブロックを書いた呼び出し c が、渡すのは nil だけか
    def none?(c)
      return false unless c.block.is_a?(Prism::BlockArgumentNode)

      x = c.block.expression
      return x.is_a?(Prism::NilNode) unless x.is_a?(Prism::LocalVariableReadNode)

      d = enclosing(c, Prism::DefNode)
      !d.nil? && @free.include?(d.name) && removable?(d) && !all_passed?(d) && d.parameters.block.name == x.name
    end

    # 呼び出し c のブロックが届きうるメソッドの名前
    def reached(c)
      name = c.is_a?(Prism::CallNode) ? c.name : enclosing(c, Prism::DefNode)&.name
      name == :new ? %i[new initialize] : [name]
    end

    # `...` を `*r, **k` に。キーワードを、受け取り方の違う2つ以上のメソッドに渡すものは、`...` のままのほうがよく読める
    def spread(d)
      given = descendants(d).grep(Prism::ForwardingArgumentsNode)
      keyed = !@plain.include?(d.name)
      return if keyed && given.size != 1
      # Proc は、空の `**k` があると、1つの配列を分けない
      return if given.any? { |n| (c = @parent[@parent[n]]).is_a?(Prism::YieldNode) || (c.is_a?(Prism::CallNode) && %i[call yield === []].include?(c.name)) }

      rest = temp
      both = ["*#{rest}", *("**#{temp}" if keyed)].join(", ")
      given.each { |n| @edits[n] = -> { both } }
      @edits[d.parameters.keyword_rest] = -> { both }
    end

    def remove(d)
      b = d.parameters.block
      own_call_args(d).each { |c| @edits[c] = -> { unblocked(c) } }
      left = uses(d).any? { |u| !@parent[u].is_a?(Prism::BlockArgumentNode) }
      list = d.parameters.compact_child_nodes - [b]
      @edits[d] = -> { rebuilt_def(d, list.map { |p| text(p) }, left ? ["#{b.name} = nil"] : []) }
    end

    # `f(x, &b)` の `&b` を除いた文面
    def unblocked(c)
      from = c.location.start_offset
      last = c.arguments || c.message_loc || c.opening_loc
      head = render(from, last.is_a?(Prism::ArgumentsNode) ? last.location.end_offset : last.end_offset, [c.receiver, c.arguments].compact)
      return head if c.opening_loc.nil?

      c.arguments ? "#{head}#{c.closing_loc.slice}" : head
    end
  end
end
