# frozen_string_literal: true

module SourceRewrite
  # ふつうのクラスに書いた `to_proc`（docs/decisions/2026-12-24-implicit-conversions-2.md）。
  #
  # `f(&x)` は、x が Proc でも nil でもなければ `x.to_proc` を呼ぶ。メソッドの名前を __sr_to_proc に変え、`&x` に変換を書き出す。
  #
  #   xs.map(&v)  →  xs.map(&__sr_block_of(v))
  class ToProcPass < Pass
    include Prelude

    NAME = "#{PREFIX}to_proc"
    REFLECTION = /\b(?:method_missing|def\s+self\.(?:to_s|name|inspect)|respond_to_missing\?|instance_methods?|public_methods?|method_defined\?|methods|define_method|undef|undef_method|remove_method|prepend|refine|
                       instance_eval|class_eval|module_eval|class_exec|eval|binding|Marshal|ObjectSpace|Ractor|extend|alias_method)(?!\w)/xn
    # 足す関数が呼ぶメソッド
    CALLED = %i[nil? is_a? respond_to? raise class].freeze

    private

    def plan
      # 組み込みのクラスに足した to_proc は、CorePass が扱う
      defs = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.name == :to_proc && !((c = owner_class(n)) && CORE_NAMES.include?(c.name)) }
      return if defs.empty?
      raise GiveUp if code.match?(REFLECTION) || @nodes.any? { |n| n.is_a?(Prism::DefNode) && CALLED.include?(n.name) } || first_statement.nil? || !defs.all? { |d| plain_owner?(d) }

      defs.each { |d| @edits[d] = -> { rename(d) } }
      @nodes.each { |n| visit(n) }
      prepend_definitions { helpers }
    rescue GiveUp
      @edits.clear
    end

    def plain_owner?(d)
      c = owner_class(d)
      d.receiver.nil? && d.parameters.nil? && c && unconditional?(d) && !c.slice.match?(/\b(?:private|protected)\b/) &&
        (c.superclass.nil? || (c.superclass.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.superclass.name))) &&
        descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
    end

    # `puts "to_proc"` のように、書き出すだけの文字列か
    def printed?(n)
      c = @parent[@parent[n]]
      # `p` は引数を返す
      n.is_a?(Prism::StringNode) && c.is_a?(Prism::CallNode) && c.receiver.nil? && %i[puts p print].include?(c.name) && !method_names.include?(c.name) && (c.name != :p || @parent[@parent[c]].is_a?(Prism::ProgramNode))
    end

    # どの to_proc も、書き出しと Proc を作ることのほかに何もしないか
    def still?
      return @still unless @still.nil?

      @still = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == :to_proc }.all? do |d|
        outside = descendants(d).reject { |x| enclosing(x, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode) != d }
        outside.all? { |x| !x.is_a?(Prism::CallNode) || x.receiver.nil? && %i[puts p proc lambda].include?(x.name) && !method_names.include?(x.name) && (x.arguments&.arguments || []).all? { |a| [Prism::StringNode, Prism::SymbolNode, Prism::IntegerNode].any? { a.is_a?(_1) } } } &&
          outside.none? { |x| x.class.name.match?(/Write|Target|Yield/) }
      end
    end

    def rename(n)
      at = n.name_loc
      "#{render(n.location.start_offset, at.start_offset, [])}#{NAME}#{render(at.end_offset, n.location.end_offset, n.compact_child_nodes)}".b
    end

    def visit(n)
      case n
      when Prism::SymbolNode, Prism::StringNode then raise GiveUp if n.unescaped == "to_proc" && !printed?(n)
      when Prism::DefinedNode then raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::CallNode) && x.name == :to_proc }
      when Prism::BlockArgumentNode
        x = n.expression
        return if x.nil? || x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::LambdaNode) || x.is_a?(Prism::NilNode) || own_block?(n)

        # `f(*a, &x)` と `f(**h, &x)` は、x.to_proc が a や h を書き換えると、書き換えた後の中身を渡すことがある
        raise GiveUp if splat_beside?(n) && !still?

        edit(n) { "&#{PREFIX}block_of(#{text(x)})" }
      when Prism::CallNode
        return unless n.name == :to_proc
        raise GiveUp if n.arguments || n.block || n.safe_navigation?

        edit(n) { "#{PREFIX}proc_of(#{n.receiver ? text(n.receiver) : "self"})" }
      end
    end

    # メソッドが受け取った `&b` をそのまま渡す（Proc か nil）。ブロックの中の同じ名前の変数は別のもの
    def own_block?(n)
      d = enclosing(n, Prism::DefNode)
      up, depth = @parent[n], 0
      until up.nil? || up.equal?(d)
        depth += 1 if up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode)
        up = @parent[up]
      end
      name = d&.parameters&.block&.name
      n.expression.is_a?(Prism::LocalVariableReadNode) && n.expression.depth == depth && name == n.expression.name && descendants(d).none? { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == name }
    end

    def splat_beside?(n)
      @parent[n].arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::SplatNode) || (a.is_a?(Prism::KeywordHashNode) && a.elements.any? { |e| e.is_a?(Prism::AssocSplatNode) }) }
    end

    def edit(n, &body)
      raise GiveUp if heredocs_in?(n)

      @edits[n] = body
    end

    def helpers
      own = "!x.is_a?(Proc) && !x.is_a?(Method) && !x.is_a?(Symbol) && x.respond_to?(:#{NAME})"
      # 組み込みのクラスに足した to_proc は、後で CorePass が呼ぶ
      core = @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == :to_proc && (c = owner_class(d)) && CORE_NAMES.include?(c.name) }
      error = "raise TypeError, \"no implicit conversion of \#{x.class} into Proc\" unless x.is_a?(Proc) || x.is_a?(Method) || x.is_a?(Symbol) || x.is_a?(Hash) || x.respond_to?(:#{NAME}); " unless core
      "def #{PREFIX}block_of(x); return x if x.nil?; #{error}return x unless #{own}; f = x.#{NAME}; " \
        "f.is_a?(Proc) ? f : raise(TypeError, \"can't convert \#{x.class} to Proc (\#{x.class}#to_proc gives \#{f.class})\"); end; " \
        "def #{PREFIX}proc_of(x) = #{own} ? x.#{NAME} : x.to_proc; "
    end
  end
end
