# frozen_string_literal: true

module SourceRewrite
  # Struct・Data のメンバーの並びを、文面から計算して Symbol のリテラルで書く（docs/decisions/2026-12-25-anonymous-records.md）。
  #
  #   KEYS = %i[x y].freeze; P = Struct.new(*KEYS)     → P = Struct.new(:x, :y)
  #   S = Struct.new(*%w[a b].map(&:to_sym))           → S = Struct.new(:a, :b)
  #   S = Struct.new(*DEFAULTS.keys)・Struct.new(nil, :a)
  #
  # 読むのは、1度だけ代入して、どこでも書き換えていない定数とローカル変数だけ。
  class RecordMembersPass < Pass
    MAKERS = { Struct: :new, Data: :define }.freeze
    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze
    SCOPES = [*SPACES, Prism::SingletonClassNode, Prism::DefNode, Prism::ProgramNode].freeze
    # 組み込みの動きが変わりうるもの
    OPENED = %i[Array Hash Symbol String Enumerable Comparable Kernel Object NilClass BasicObject].freeze
    REFUSED = /\b(?:refine|using|eval|binding|const_set|remove_const|instance_eval|class_eval|prepend|ObjectSpace|local_variable_set|define_method|BEGIN)\b/n
    # 受け手を変えず、受け手の中身も渡さないメソッド
    READERS = %i[size length empty? include? member? key? has_key? keys count join inspect to_s hash frozen? freeze == !=].freeze
    # 相手に受け手か中身を渡しうるもの。相手がリテラルのときだけ読む
    ASKERS = %i[== != include? member? key? has_key? count].freeze
    # 中身を渡すが、中身が Symbol や数なら変えようがないもの
    LENDERS = %i[sum each each_with_index each_pair each_key map collect sort reverse first last values [] fetch to_a to_h zip select reject filter_map any? all? none? dup].freeze

    # 受け手そのものを返しうるもの。返った値の行き先も見る
    SELVES = %i[each each_with_index each_pair each_key to_a to_h to_s freeze].freeze

    # 計算できない
    Unknown = Class.new(StandardError)

    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| maker?(n) && !plain?(n) }
      return if news.empty? || code.match?(REFUSED) || @nodes.any? { |n| SPACES.include?(n.class) && OPENED.include?(n.name) || n.is_a?(Prism::DefNode) && n.receiver && n.name != :new && (READERS + LENDERS + %i[to_sym intern]).include?(n.name) || n.is_a?(Prism::DefNode) && %i[p puts print].include?(n.name) }

      news.each do |n|
        @site = n
        members = members_of(n)
        @edits[n.arguments] = -> { members.map { |m| m.is_a?(Symbol) ? m.inspect : inner(m) }.join(", ") }
      rescue Unknown
        next
      end
    end

    def maker?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && MAKERS[n.receiver.name] == n.name && n.arguments && !heredocs_in?(n.arguments)

    def plain?(n) = n.arguments.arguments.all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::KeywordHashNode) }

    # メンバーの Symbol と、後ろのキーワードのノード
    def members_of(n)
      as = n.arguments.arguments
      as = as.drop(1) if n.receiver.name == :Struct && as[0].is_a?(Prism::NilNode)
      kws = as.last.is_a?(Prism::KeywordHashNode) ? [as.last] : []
      list = as.take(as.size - kws.size).flat_map { |a| a.is_a?(Prism::SplatNode) && a.expression ? array(value(a.expression)) : [value(a)] }
      raise Unknown unless list.any? && list.all? { |m| m.is_a?(Symbol) && m.inspect.match?(/\A:[a-z_]\w*\z/) } && list.uniq.size == list.size

      list + kws
    end

    def array(v) = v.is_a?(Array) ? v : raise(Unknown)

    # リテラルと、1度だけ代入した名前と、いくつかの組み込みのメソッドだけでできた式の値
    def value(n)
      case n
      when Prism::SymbolNode then n.unescaped.to_sym
      when Prism::StringNode then n.unescaped
      when Prism::IntegerNode then n.value
      when Prism::ArrayNode then n.elements.map { |e| value(e) }
      when Prism::HashNode then n.elements.to_h { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) ? [value(e.key), entry(e.value)] : raise(Unknown) }
      when Prism::ParenthesesNode
        raise Unknown unless n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1

        value(n.body.body[0])
      when Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::LocalVariableReadNode then value(written(n).value)
      when Prism::CallNode then call(n)
      else raise Unknown
      end
    end

    # Hash の値。使わなければ、わからないままでよい。Struct.new の引数に直接書いたものは、消えると計算もしなくなる
    def entry(n)
      value(n)
    rescue Unknown
      raise if descendants(@site.arguments).any? { |x| x.equal?(n) }

      n
    end

    def call(n)
      raise Unknown if n.receiver.nil? || n.safe_navigation?

      v = value(n.receiver)
      as = n.arguments&.arguments || []
      return mapped(v, n) if %i[map collect].include?(n.name) && as.empty?
      raise Unknown if n.block

      case [n.name, as.size]
      in [:freeze, 0] then v
      in [:keys, 0] if v.is_a?(Hash) then v.keys
      in [:reverse, 0] if v.is_a?(Array) then v.reverse
      in [:sort, 0] if v.is_a?(Array) && [String, Symbol].any? { |k| v.all?(k) } then v.sort
      in [:to_sym | :intern, 0] if v.is_a?(String) || v.is_a?(Symbol) then v.to_sym
      in [:[] | :fetch, 1] if v.is_a?(Hash) then known(v[value(as[0])])
      else raise Unknown
      end
    end

    def known(v) = v.nil? || v.is_a?(Prism::Node) ? raise(Unknown) : v

    # `map(&:to_sym)` と `map { |s| s.to_sym }`
    def mapped(v, n)
      b = n.block
      to_sym = case b
               when Prism::BlockArgumentNode then b.expression.is_a?(Prism::SymbolNode) && %w[to_sym intern].include?(b.expression.unescaped)
               when Prism::BlockNode then b.slice.b.match?(/\A(?:\{|do) *\|(\w+)\| *\1\.(?:to_sym|intern) *(?:\}|end)\z/n)
               end
      raise Unknown unless to_sym && v.is_a?(Array) && v.all? { |s| s.is_a?(String) || s.is_a?(Symbol) }

      v.map(&:to_sym)
    end

    # 名前 n に値を入れる、ただ1つの代入
    def written(n)
      local = n.is_a?(Prism::LocalVariableReadNode)
      scope = enclosing(n, *SCOPES)
      same = @nodes.select { |x| x.respond_to?(:name) && x.name == n.name && x.class.name.match?(local ? /LocalVariable|Parameter/ : /::(?:Constant|Class|Module)/) && (!local || enclosing(x, *SCOPES).equal?(scope)) }
      writes = same.reject { |x| read?(x) }
      w = writes[0]
      raise Unknown unless writes.size == 1 && (w.is_a?(Prism::ConstantWriteNode) || w.is_a?(Prism::LocalVariableWriteNode)) && w.location.end_offset <= n.location.start_offset && always?(w)
      raise Unknown unless local || reaches?(n, w)

      # 文字列か入れ子の配列が中にあれば、`freeze` しても中身は書き換えられる
      top = w.value
      top = top.receiver while frozen?(top) && top.receiver
      deep = descendants(top).any? { |x| !x.equal?(top) && (x.is_a?(Prism::ArrayNode) || x.is_a?(Prism::HashNode) || x.is_a?(Prism::StringNode)) }
      raise Unknown unless same.all? { |x| x.equal?(w) || frozen?(w.value) && !deep || after?(x) || untouched?(x, deep) }

      w
    end

    # 定数の読み n が、w で入れた定数に着くか。`A::K` は、A の本体で入れたもの
    def reaches?(n, w)
      return false if n.is_a?(Prism::ConstantPathNode) && code.match?(/\bprivate_constant\b/n)

      space = enclosing(w, *SPACES)
      return space.nil? ? n.parent.nil? : n.parent&.slice == space.constant_path.slice && enclosing(space, *SPACES).nil? if n.is_a?(Prism::ConstantPathNode)

      space.nil? || descendants(space).any? { |x| x.equal?(n) }
    end

    def read?(x) = x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::ConstantPathNode) || x.is_a?(Prism::LocalVariableReadNode)

    def frozen?(v) = v.is_a?(Prism::CallNode) && v.name == :freeze

    # x が動くのは、いま書き換える Struct.new が、1度だけ動いた後か
    def after?(x)
      up = @site
      up = @parent[up] while @parent[up].is_a?(Prism::ConstantWriteNode)
      x.location.start_offset >= @site.location.end_offset && always?(up)
    end

    # トップレベルから、クラスの本体の文だけをたどって着くか
    def always?(n)
      up = @parent[n]
      up.is_a?(Prism::ProgramNode) || ((up.is_a?(Prism::StatementsNode) || SPACES.include?(up.class)) && always?(up))
    end

    # x を読んでも、値が書き換わらないか
    def untouched?(x, deep)
      up = @parent[x]
      # `chg(*xs)` は、要素の文字列を渡す
      return !deep || (c = @parent[@parent[up]]).is_a?(Prism::CallNode) && maker?(c) if up.is_a?(Prism::SplatNode)
      return true if (up.is_a?(Prism::AssocSplatNode) && !deep)
      if up.is_a?(Prism::ArgumentsNode) && (up = @parent[up]).is_a?(Prism::CallNode)
        return up.receiver.nil? && (%i[puts print].include?(up.name) || (up.name == :p && kept?(up, deep)))
      end
      return true if up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::EmbeddedStatementsNode)
      return false unless up.is_a?(Prism::CallNode) && up.receiver.equal?(x)

      # `ks == x` は、x が自分で決めた to_ary や == に、名前の配列か中の文字列を渡しうる
      return false if ASKERS.include?(up.name) && !up.arguments&.arguments.to_a.all? { |a| constant?(a) }
      return false if deep && up.block && !for_members?(up)
      return LENDERS.include?(up.name) && lent?(up) if deep && LENDERS.include?(up.name)

      (READERS + LENDERS).include?(up.name) && (!SELVES.include?(up.name) || kept?(up, deep))
    end

    # 名前の値そのものを返す式 c の結果を、捨てるか、書き換えずに読むだけか
    def kept?(c, deep)
      up = @parent[c]
      return true if up.is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || !up.body.last.equal?(c))

      up.is_a?(Prism::ConstantWriteNode) || up.is_a?(Prism::LocalVariableWriteNode) ? false : untouched?(c, deep)
    end

    # 中の文字列か配列を返しうる呼び出し c の結果が、書き換わらないか
    def lent?(c) = for_members?(c) || (!(%i[any? all? none? sum].include?(c.name) && c.arguments) && untouched?(c, true))

    # `w.map(&:to_sym)` のように、新しい Symbol の配列を作るものか
    def for_members?(c)
      %i[map collect].include?(c.name) && !c.block.nil? && !mapped([], c).nil?
    rescue Unknown
      false
    end
  end
end
