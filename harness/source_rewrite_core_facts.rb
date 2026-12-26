# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスを開く形の書き換え（CorePass・CoreSingletonPass）が使う、文面から分かること。
  #
  # おもなものは「この名前のメソッドは、トップレベルの i 番目の文より前には呼ばれない」（docs/decisions/2026-12-24-core-class-stages.md）。
  #
  # 上から順に動かしたとき、i 番目より前の文が動かすのは、その文に直接書いた式と、そこから名前をたどって呼べる、i 番目より前に書いた def
  # だけになる。呼ぶ相手は名前だけで見る（同じ名前の def は全部呼ばれうるとする）。組み込みのメソッドが中で呼ぶ名前は、いつも呼ばれうる。
  module CoreFacts
    # 文面に呼び出しが出ないまま呼ばれうる名前
    UNWRITTEN = %i[initialize initialize_copy initialize_dup initialize_clone new inherited included extended prepended to_s inspect to_a to_ary to_str to_h to_hash to_proc
                   to_sym to_i to_int to_f to_r to_c to_path to_io to_open to_json each each_pair hash eql? equal? == != === =~ ! <=> < > <= >= + - * / << [] []= call coerce
                   respond_to? respond_to_missing? method_missing const_missing message exception full_message detailed_message backtrace succ begin end size length
                   dup clone write read deconstruct deconstruct_keys marshal_dump marshal_load _dump step key? name].freeze
    # 渡した Symbol の名前のメソッドを呼ぶもの
    NAMED = %i[send __send__ public_send method public_method respond_to? inject reduce enum_for to_enum].freeze

    private

    # このファイルが組み込みのクラスの中に置いた定数か（`class Integer::Unit` と、開いたクラスの本体の代入）。
    # 開いたクラスの中では名前だけで読める
    def core_constant?(name)
      @core_constants ||= @nodes.of(Prism::ConstantPathNode, Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).filter_map do |n|
        case n
        when Prism::ConstantPathNode then n.name if n.parent.respond_to?(:name) && CORE_NAMES.include?(n.parent.name) && !@parent[n].is_a?(Prism::CallNode)
        when Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode
          c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
          n.name if c && CORE_NAMES.include?(c.name)
        end
      end
      @core_constants.include?(name)
    end

    def tops = @root.statements.body

    # n を含むトップレベルの文の番号
    def top_index(n) = tops.rindex { _1.location.start_offset <= n.location.start_offset }

    # last 番目より前の、定義のほかに何かを動かす文の番号
    def loud_before(last)
      @loud ||= tops.each_index.reject { quiet?(tops[_1]) }
      @loud.take_while { _1 < last }
    end

    # i 番目の文が動くときに評価しうるノード（def の中身を除く。ブロックの中身は含む）
    def direct_nodes(i) = (@direct ||= {})[i] ||= outside_defs(tops[i])

    def outside_defs(n) = n.is_a?(Prism::DefNode) ? [] : [n, *n.compact_child_nodes.flat_map { outside_defs(_1) }]

    # 書いた文が動くとき、その場で動くか（あとで呼ぶ proc などの中でない）。要素を順に渡す組み込みのメソッドのブロックは、その場で動く
    def at_once?(n)
      b = enclosing(n, Prism::BlockNode, Prism::LambdaNode)
      return true if b.nil?

      c = @parent[b]
      b.is_a?(Prism::BlockNode) && c.is_a?(Prism::CallNode) && c.receiver && YieldPass::ONE.include?(c.name) && @nodes.grep(Prism::DefNode).none? { |d| d.name == c.name } && at_once?(b)
    end

    # last 番目の文より前に動きうる def の中から呼ぶ名前
    def called_before(last)
      (@called ||= {})[last] ||= begin
        loud = loud_before(last)
        loud.empty? ? {} : reach(loud.flat_map { |i| direct_nodes(i) }, last)
      end
    end

    def reach(nodes, last)
      defs = Hash.new { |h, k| h[k] = [] }
      @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode).each do |n|
        case n
        when Prism::DefNode then defs[n.name] << n if top_index(n) < last
        when Prism::AliasMethodNode then defs[n.new_name.unescaped.to_sym] << n if n.new_name.is_a?(Prism::SymbolNode)
        when Prism::CallNode
          as = n.arguments&.arguments || []
          defs[as[0].unescaped.to_sym] << n if n.name == :alias_method && as[0].respond_to?(:unescaped)
          defs[as[0].unescaped.to_sym] << n if n.name == :define_method && as[0].respond_to?(:unescaped)
        end
      end
      called = {}
      seen = {}
      todo = UNWRITTEN + nodes.flat_map { mentioned_names(_1) }
      while (name = todo.pop)
        next if seen[name]

        seen[name] = true
        defs.fetch(name, []).each do |d|
          descendants(d).each do |n|
            called_names(n).each { called[_1] = true }
            todo.concat(mentioned_names(n))
          end
        end
      end
      called
    end

    # n が呼ぶ名前
    def called_names(n)
      case n
      when Prism::CallNode then [n.name]
      when Prism::SymbolNode, Prism::StringNode
        up = @parent[n]
        c = @parent[up] if up.is_a?(Prism::ArgumentsNode)
        up.is_a?(Prism::BlockArgumentNode) || (c.is_a?(Prism::CallNode) && NAMED.include?(c.name)) || up.is_a?(Prism::AliasMethodNode) ? [n.unescaped.b.to_sym] : []
      when Prism::IndexOperatorWriteNode then [:[], :[]=, n.binary_operator]
      when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then %i[[] []=]
      when Prism::IndexTargetNode then %i[[]=]
      when Prism::CallOperatorWriteNode then [n.read_name, n.write_name, n.binary_operator]
      when Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
      when Prism::CallTargetNode then [n.name]
      else n.respond_to?(:binary_operator) ? [n.binary_operator] : []
      end
    end

    # n が呼ぶ名前と、あとで呼ばれうる名前（Symbol と文字列は、送る先の名前になりうる）
    def mentioned_names(n)
      n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) ? [n.unescaped.b.to_sym] : called_names(n)
    end
  end
end
