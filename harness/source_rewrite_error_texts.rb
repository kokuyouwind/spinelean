# frozen_string_literal: true

module SourceRewrite
  # ErrorPass の続き。例外の文面は、作ったときに1度だけ計算して写しておく。CRuby は message を読むたびに、渡した値の to_s を呼ぶので、
  # 後で変わりうる文面のファイルは読まない（docs/decisions/2026-12-27-core-inheritance-review.md）。
  #
  #   s = +"a"; e = K.new(s); s << "b"; e.message    （"ab"）
  #
  # どの値が渡した値と同じものかは追わない。渡す値が、作ったばかりの値だと文面から言えないか、例外が値を持っているときは、
  # ファイルの中の「中身を書き換える操作」が、ほかから見えない入れ物に対するものだけのときに読む。
  module ErrorTexts
    # 中身を書き換える呼び出し
    CHANGES = %i[<< []= push append concat replace insert prepend unshift pop shift clear delete delete_at delete_if keep_if fill store update setbyte force_encoding].freeze
    # 名前を渡して呼ぶもの
    NAMED = %i[send __send__ public_send method inject reduce].freeze
    # 入れ物そのものを返しうる呼び出し。値を使わなければよい
    SELVES = [*CHANGES, *%i[itself tap then to_a to_s to_str to_h to_ary freeze each each_with_index each_pair each_key each_value reverse_each map! select! reject! sort! uniq! compact! instance_eval instance_exec method send public_send]].freeze
    FRESH_CALLS = %i[+ - * / % ** inspect join size length count class format sprintf object_id].freeze
    CREATORS = %i[raise fail exception].freeze
    LITERALS = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode, Prism::InterpolatedSymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].freeze
    KINDS = /(LocalVariable|InstanceVariable|GlobalVariable|ClassVariable|Constant)(\w*)Node\z/

    private

    def text_changes?
      inside = @bodies.each_value.flat_map { |c| descendants(c) }
      loose = creations.any? { |n| handed(n).any? { |x| !fresh?(x) } }
      return true if loose && own_texts?
      return false unless loose || inside.any? { |d| d.is_a?(Prism::DefNode) && d.name == :to_s || d.class.name.match?(/InstanceVariable\w*(?:Write|Target)Node\z/) }

      # 作ったばかりの値しか渡らず、後から値を持たせる方法もなければ、例外の持つ値は、例外から読むほかに触れない
      @closed = !loose && !code.match?(/\binstance_variable_set\b/n) && inside.none? { |d| d.class.name.match?(/InstanceVariable\w*(?:Write|Target)Node\z/) && enclosing(d, Prism::DefNode)&.name != :initialize || d.is_a?(Prism::CallNode) && %i[attr_writer attr_accessor include extend].include?(d.name) }
      changed_values.any? { |r| !hidden?(r, inside) }
    end

    # 例外を作るところ
    def creations
      @creations ||= @nodes.of(Prism::CallNode, Prism::SuperNode).select do |n|
        next !@bodies.key(enclosing(n, Prism::ClassNode)).nil? if n.is_a?(Prism::SuperNode)

        CREATORS.include?(n.name) || n.name == :new && (n.receiver.nil? || !n.receiver.is_a?(Prism::ConstantReadNode) || @bodies.key?(n.receiver.name))
      end
    end

    # 作るときに渡す値。raise のはじめの引数はクラスか例外、`cause:` は文面にならない
    def handed(n)
      as = n.arguments&.arguments || []
      return [] if n.is_a?(Prism::SuperNode)

      as = as.drop(1) if %i[raise fail].include?(n.name)
      as.flat_map { |x| x.is_a?(Prism::KeywordHashNode) ? x.elements.filter_map { |e| e.is_a?(Prism::AssocNode) ? (e.value unless e.key.slice == "cause:") : e } : [x] }
    end

    def fresh?(x)
      case x
      when *LITERALS then true
      when Prism::ParenthesesNode then x.body.is_a?(Prism::StatementsNode) && fresh?(x.body.body.last)
      when Prism::CallNode then FRESH_CALLS.include?(x.name) && !method_names.include?(x.name)
      else false
      end
    end

    # 例外でない値の to_s を、このファイルが変えているか。Struct の to_s は、メンバーを変えると変わる
    def own_texts?
      return true if code.match?(/\b(?:Struct|OpenStruct)\b/n)

      @nodes.grep(Prism::DefNode).any? do |d|
        d.name == :to_s && !@bodies.value?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) &&
          !(d.body.is_a?(Prism::StatementsNode) && d.body.body.size == 1 && d.body.body[0].is_a?(Prism::StringNode))
      end
    end

    # 中身を書き換える操作の、相手の式。わからなければ nil
    def changed_values
      @nodes.filter_map do |n|
        case n
        when Prism::CallNode
          next [n.receiver] if CHANGES.include?(n.name) || n.name.end_with?("!") && !%i[! !=].include?(n.name)

          [nil] if NAMED.include?(n.name) && change_name?(n.arguments&.arguments&.first)
        when Prism::BlockArgumentNode then [nil] if change_name?(n.expression)
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode then [n.receiver]
        end
      end.map(&:first)
    end

    def change_name?(x) = x.is_a?(Prism::SymbolNode) && (CHANGES.include?(x.unescaped.to_sym) || x.unescaped.match?(/\w!\z/))

    # r が、この名前だけから触れる入れ物か。書いたリテラルだけが入り、呼び出しの受け手か、出力・式展開にだけ使う変数
    def hidden?(r, inside)
      # `$__sr_…` は、前の段が足した入れ物
      return true if r.is_a?(Prism::GlobalVariableReadNode) && (%i[$stdout $stderr].include?(r.name) || r.name.start_with?("$#{PREFIX}")) || r.is_a?(Prism::ConstantReadNode) && %i[STDOUT STDERR ENV].include?(r.name)
      return false unless r && (kind = r.class.name[KINDS, 1]) && r.class.name.end_with?("ReadNode")

      # attr_reader と instance_variable_get は、@x を外へ渡す
      return false if kind == "InstanceVariable" && @nodes.grep(Prism::SymbolNode).any? { |x| x.unescaped.delete_prefix("@") == r.name.to_s.delete_prefix("@") }

      @hidden ||= {}
      @hidden.fetch([kind, r.name]) do |key|
        uses = @nodes.select { |x| x.respond_to?(:name) && x.name == r.name && x.class.name.match?(/::#{kind}\w*Node\z/) || kind == "LocalVariable" && x.class.name.end_with?("ParameterNode") && x.respond_to?(:name) && x.name == r.name }
        outer = (uses & inside).empty?
        @hidden[key] = (kind == "LocalVariable" || outer) && uses.all? { |x| hidden_use?(x, kind, @closed && outer) }
      end
    end

    # closed なら、入れ物がほかへ渡っていても、例外には届かない
    def hidden_use?(x, kind, closed)
      return container?(x.value) && (closed || !value_used?(x)) if x.class.name.end_with?("::#{kind}WriteNode")
      return false unless x.class.name.end_with?("::#{kind}ReadNode")
      return true if closed
      up = @parent[x]
      return true if up.is_a?(Prism::CallNode) && up.receiver.equal?(x) && FRESH_CALLS.include?(up.name)
      return false if creations.any? { |n| n.location.start_offset <= x.location.start_offset && x.location.end_offset <= n.location.end_offset }


      case up
      when Prism::CallNode then up.receiver.equal?(x) && (!SELVES.include?(up.name) || !value_used?(up))
      when Prism::ArgumentsNode then @parent[up].is_a?(Prism::CallNode) && @parent[up].receiver.nil? && %i[puts print].include?(@parent[up].name) || @parent[up].is_a?(Prism::CallNode) && @parent[up].name == :p && !value_used?(@parent[up])
      when Prism::EmbeddedStatementsNode then true
      when Prism::StatementsNode then @parent[up].is_a?(Prism::EmbeddedStatementsNode) || !value_used?(x)
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode then up.receiver.equal?(x)
      else false
      end
    end

    def container?(v)
      v = v.receiver while v.is_a?(Prism::CallNode) && v.name == :+@
      return true if [Prism::ArrayNode, Prism::HashNode, Prism::StringNode, Prism::InterpolatedStringNode].include?(v.class)

      v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && %i[Array Hash String Set Queue].include?(v.receiver.name) && !defines?(v.receiver.name)
    end
  end
end
