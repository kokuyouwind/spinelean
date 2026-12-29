# frozen_string_literal: true

require_relative "source_rewrite_random"
require_relative "source_rewrite_hidden_class"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # 値で結果が変わりうる乱数を、外から渡す整数の列から作る（docs/decisions/2026-12-25-random-input.md）。
  #
  #   rand(6) + 1                         Random__sr.kernel(6) + 1
  #   Random.new(42)                      Random__sr_v.new(42)
  #   xs.shuffle(random: r)               Random__sr.shuffle(xs, r)
  #
  # どの値が出ても同じ結果になると文面から言い切れるファイルは、次の RandomPass に任せる。代わりの定義は harness/library_sources/random.rb
  class RandomDrawPass < Pass
    include Prelude
    include HiddenClass

    NAME = "Random__sr_v"
    MAIN = "Random__sr.main"
    SOURCE = File.join(__dir__, "library_sources", "random.rb")
    WORDS = /\b(?:rand|srand|Random|sample|shuffle)\b/n
    # オブジェクトの中身やクラスの名前を見せるもの、Spinel にないもの。`(-Float::INFINITY).rationalize` は、意味論の例外のメッセージが誤っている
    HIDDEN = /\b(?:Marshal|_dump|_load|ObjectSpace|Ractor|instance_variables|instance_variable_get|instance_variable_set|instance_eval|instance_exec|method_defined\?|instance_methods?|methods|method_missing|ancestors|refine|urandom|rationalize|SecureRandom)\b/n
    ASKS = %i[is_a? kind_of? instance_of?].freeze

    # 定義の本体: { Random__sr_v: { 名前 => [1行の文面, 中で呼ぶ名前] }, Random__sr: … }
    def self.library
      @library ||= Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body.to_h do |n|
        [n.constant_path.slice, n.body.body.grep(Prism::DefNode).to_h { |d| [d.name, [LibraryPass.one_line(d.slice), names_in(d)]] }]
      end
    end

    def self.names_in(node)
      stack = [node]
      names = []
      while (n = stack.pop)
        names << n.name if n.is_a?(Prism::CallNode)
        stack.concat(n.compact_child_nodes)
      end
      names.uniq
    end

    private

    def plan
      return unless @src.match?(WORDS)
      return if RandomPass.new(@src.dup.force_encoding(@enc), @root, @counter).settled? || code.match?(HIDDEN) || own_names?

      @helpers = []
      calls = @nodes.grep(Prism::CallNode)
      calls.each { |c| draw(c) }
      @nodes.grep(Prism::ConstantReadNode).each { |n| constant(n) if n.name == :Random }
      return if @edits.empty?

      raise GiveUp if @nodes.grep(Prism::ConstantPathNode).any? { |n| n.slice.match?(/\bRandom\b/) }
      calls.each { |c| compare(c) if %i[== != eql? hash].include?(c.name) }

      # ディレクトリの並ぶ順（FilePass の Files__sr.mixed）だけに使うなら、Random の値はプログラムから見えない
      @inside = @edits.keys.all? { |c| enclosing(c, Prism::ModuleNode)&.name == :Files__sr }
      hide_classes({ NAME => "Random" }) unless @inside
      prepend_definitions { "#{definitions} $#{PREFIX}random_seeds = {}; $#{PREFIX}random_main = #{NAME}.new;" }
    end

    # 使うメソッドと、そこから呼ぶメソッドの定義
    def definitions
      lib = RandomDrawPass.library
      queue = (@inside ? %i[initialize main] : %i[initialize to_s inspect main]) + RandomDrawPass.names_in(@root) + @helpers
      seen = {}
      while (m = queue.shift)
        next if seen[m]

        next if @inside && %i[to_s inspect].include?(m)

        seen[m] = true
        lib.each_value { |defs| queue.concat(defs[m][1]) if defs.key?(m) }
      end
      lib.map { |c, defs| "#{c == NAME ? "class" : "module"} #{c}; #{defs.filter_map { |m, (text, _)| text if seen[m] }.join("; ")}; end;" }.join(" ")
    end

    # 代わりの関数の呼び出し
    def helper(name, *args)
      "Random__sr.#{name}(".b + args.map(&:b).join(", ".b) + ")".b
    end

    # node を、関数 name を使う文面に書き換える
    def use(node, name, &text)
      @helpers << name
      @edits[node] = text
    end

    # 同じ名前のメソッドを、ファイルが定義するか、名前で呼ぶか
    def own_names?
      names = RandomPass::NAMES + %i[seed bytes state]
      @nodes.any? do |n|
        case n
        when Prism::DefNode then names.include?(n.name) || n.name == :nil? # 足す関数が `nil?` を呼ぶ
        when Prism::CallNode then n.name == :state
        when Prism::SymbolNode then names.include?(n.unescaped.to_sym) && !@parent[n].is_a?(Prism::AssocNode)
        when Prism::StringNode then n.unescaped.b.match?(/\A(?:s?rand|sample|shuffle!?)\z/n)
        when Prism::ClassNode, Prism::ModuleNode then %w[Random Kernel Array].include?(n.constant_path.slice.delete_prefix("::"))
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode then n.name == :Random
        end
      end
    end

    def draw(c)
      kernel = c.receiver.nil? || c.receiver.slice == "Kernel"
      random = c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Random
      case c.name
      when :rand
        return unless kernel || random

        a = plain_arguments(c, 0..1)
        if a.empty? then use(c, :float) { helper(:float, MAIN) }
        elsif kernel then use(c, :kernel) { helper(:kernel, text(a[0])) }
        else use(c, :own) { helper(:own, MAIN, text(a[0])) }
        end
      when :srand
        return unless kernel || random

        a = plain_arguments(c, 0..1)
        f = dropped?(c) ? :reseed : :srand
        use(c, f) { helper(f, a.empty? ? ":none" : text(a[0])) }
      when :seed then use(c, :main) { "#{MAIN}.seed" } if random && plain_arguments(c, 0..0)
      when :random_number then plain_arguments(c, 0..1).then { |a| use(c, :main) { "#{MAIN}.random_number(#{a.map { |x| text(x) }.join})" } } if random
      when :new_seed then use(c, :draw) { helper(:draw) } if random && plain_arguments(c, 0..0)
      when :bytes then plain_arguments(c, 1..1).then { |a| use(c, :main) { "#{MAIN}.bytes(#{text(a[0])})" } } if random
      when :sample, :shuffle, :shuffle! then pick(c) unless c.receiver.nil?
      when :new then plain_arguments(c, 0..1) if random
      end
    end

    # 値を使わない文か
    def dropped?(c)
      up = @parent[c]
      up.is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || !up.body.last.equal?(c))
    end

    def plain_arguments(c, sizes)
      a = c.arguments&.arguments.to_a
      raise GiveUp if c.block || c.safe_navigation? || !sizes.cover?(a.size) || a.any? { |x| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { x.is_a?(_1) } || heredocs_in?(x) }

      a
    end

    def pick(c)
      a = c.arguments&.arguments.to_a.dup
      raise GiveUp if c.block || c.safe_navigation? || heredocs_in?(c)

      if a.last.is_a?(Prism::KeywordHashNode)
        e = a.pop.elements
        raise GiveUp unless e.size == 1 && e[0].is_a?(Prism::AssocNode) && e[0].key.slice == "random:" && !e[0].value.is_a?(Prism::ImplicitNode)

        from = e[0].value
      end
      raise GiveUp if a.size > (c.name == :sample ? 1 : 0) || a.any? { |x| [Prism::SplatNode, Prism::ForwardingArgumentsNode].any? { x.is_a?(_1) } }

      f = a.any? ? :sample_n : c.name
      use(c, f) { helper(f, *[c.receiver, *a].map { |x| text(x) }, from ? text(from) : MAIN) }
    end

    # 乱数を作るものどうしの `==`
    def compare(c)
      sides = [c.receiver, *c.arguments&.arguments]
      return unless sides.any? { |x| generator?(x) }
      raise GiveUp unless %i[== !=].include?(c.name) && sides.all? { |x| generator?(x) }

      use(c, :same) { "(#{helper(:same, *sides.map { |x| text(x) })} #{c.name} true)" }
    end

    # 呼び出しの受け手のほかに Random と書いたところ
    def constant(n)
      up = @parent[n]
      if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
        raise GiveUp unless %i[new rand random_number srand seed new_seed bytes].include?(up.name)

        @edits[n] = -> { NAME } if up.name == :new
      elsif up.is_a?(Prism::ArgumentsNode) && ASKS.include?(@parent[up].name) then @edits[n] = -> { NAME }
      else raise GiveUp
      end
    end

    # 意味論に Random というクラスの値はないので、`r.class` は対象外で止める
    def asked_class(n, hidden) = super(n, hidden.transform_values { "#{PREFIX}out_of_model(\"the class Random as a value\")" })

    # seen: たどった変数（`a = b` と `b = a` の両方があると終わらない）
    def generator?(n, seen = [])
      return n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Random && n.name == :new if n.is_a?(Prism::CallNode)

      n.is_a?(Prism::LocalVariableReadNode) && !seen.include?(n.name) && @nodes.grep(Prism::LocalVariableWriteNode).any? { |w| w.name == n.name && generator?(w.value, seen + [n.name]) }
    end
  end
end
