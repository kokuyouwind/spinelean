# frozen_string_literal: true

module SourceRewrite
  # `method_missing` を持つクラスの値（と、それを中に持つ値）が、どの式・変数・引数に来うるかを数え上げる
  # （docs/decisions/2026-12-24-method-table.md）。変数・インスタンス変数・メソッドは名前だけで区別し、来うるものを落とさない側に倒す。
  # Ruby が値に暗黙に問い合わせる変換（`puts x` の to_ary、`*x` の to_a など）は method_missing を呼ぶので、
  # そのようなところに来うるファイルは書き換えない。
  class MissingFlow
    # 式の値のビット。OWN は method_missing を持つもの、HELD はそれを要素に持つ配列・Hash など、NEST は HELD か NEST のものを要素に持つもの
    OWN = 1
    HELD = 2
    NEST = 4
    WITHIN = HELD | NEST
    ANY = OWN | WITHIN

    # b のものを要素に入れた値と、b のものから要素を取り出した値
    def self.wrap(b) = (b & OWN != 0 ? HELD : 0) | (b & WITHIN != 0 ? NEST : 0)
    def self.element(b) = (b & HELD != 0 ? OWN : 0) | (b & NEST != 0 ? WITHIN : 0)
    # 結果に受け手や引数が残らない組み込みのメソッド
    PLAIN = %i[class to_s inspect == != ! nil? is_a? kind_of? instance_of? size length count empty? any? all? none? one? include? member? hash object_id __id__ respond_to?
               name join frozen? key? has_key? index equal? eql? <=> puts print instance_variable_defined? object_id message full_message start_with? end_with?].freeze
    # 要素を取り出さず、配列や Hash を返すもの
    KEEP = %i[map collect select filter reject sort sort_by to_a entries reverse take drop uniq compact each each_with_index each_pair each_value each_key dup clone freeze values keys
              push << append unshift group_by partition each_slice each_cons with_index each_entry reverse_each lazy].freeze
    # 要素を1つ返すもの（数や Range の引数があれば、配列かもしれない）
    ELEMENT = %i[fetch find detect min_by max_by sample delete next shift pop first last dig delete_at at].freeze
    # 引数の値を変換せず、要素に入れるか、そのまま返すか、`==`・`equal?` で比べるだけのもの
    STORING = %i[p << push append unshift add add? store equal? fetch instance_variable_set itself is_a? inspect key? delete].freeze
    COMPARING = %i[== != include? member? index delete eql? ===].freeze
    # 受け手が文字列か配列なら、引数を変換するもの
    ASKING = %i[index include? delete fetch].freeze
    # 要素を2つ以上のブロックの引数に渡すが、要素そのものは分けないもの
    PAIRING = %i[each_with_index each_with_object inject reduce each_pair with_index with_object map_with_index].freeze
    # 要素に暗黙の変換を問い合わせるもの
    CONVERTING = %i[flatten flatten! flat_map collect_concat join sum transpose zip product to_h + - & | concat replace combination pack assoc rassoc to_set
                    <=> == != === eql? sort sort! max min minmax dig * % format].freeze

    # ブロックの値を、受け手の中に入れるもの
    FILLING = %i[map! collect! fill merge! update transform_values! transform_keys!].freeze

    # 引数を、受け手の中に入れうる組み込みのメソッド。SET_FILLING は、受け手が Set か Queue のときだけ
    GROWING = %i[<< push append unshift prepend insert concat replace fill store []= merge! update default= instance_variable_set].freeze
    SET_FILLING = %i[add add? merge enq].freeze

    # 数の受け手が、引数に coerce を尋ねる演算子
    COERCING = %i[+ - * / % ** < <= > >= <=> & | ^ div modulo divmod fdiv remainder quo pow].freeze

    # このファイルのクラスが継承しうる、値を中に持つ組み込みのクラス
    BUILTIN_CLASSES = [Object, Array, Hash, Struct, String, Set, Range, Integer, Float, Enumerator::Lazy, Proc, Method, Module, Exception, Thread, Queue, Fiber, Mutex, IO].freeze

    # family は method_missing を持つクラス（とその子孫）の名前、singles はクラスそのものが持つもの、
    # stubs は method_missing に行く名前か（手続き）、asks は to_str などへの respond_to_missing? が true になりうるか
    def initialize(nodes, parent, family:, singles:, stub:, asks:)
      @nodes = nodes
      @parent = parent
      @family = family
      @singles = singles
      @stub = stub
      @asks = asks
      @names = Hash.new(0)
      @defs = nodes.grep(Prism::DefNode).group_by(&:name)
      @sets = nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && %i[Set Queue].include?(n.name) || n.is_a?(Prism::CallNode) && n.name == :to_set }
      @readers = nodes.grep(Prism::CallNode).select { %i[attr_reader attr_accessor attr_writer].include?(_1.name) }
                      .flat_map { |c| c.arguments&.arguments || [] }.filter_map { _1.unescaped.to_sym if _1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::StringNode) }.uniq
      settle
    end

    def bits(n)
      return 0 if n.nil?

      @memo[n] ||= begin
        @memo[n] = 0
        value(n)
      end
    end

    # 暗黙の変換を問い合わせられるところに来うる式
    def converted
      @memo = {}.compare_by_identity
      @nodes.select { |n| (b = bits(n)) != 0 && !safe?(n, b) }
    end


    # 配列に変えられるかを要素に問い合わせるブロック（`|a, b|` など）で、method_missing を持つものが来うるもの
    def splitting_blocks
      @nodes.grep(Prism::BlockNode).select do |n|
        ps = n.parameters
        next false unless ps.is_a?(Prism::BlockParametersNode) ? splits?(ps.parameters) : ps.is_a?(Prism::NumberedParametersNode) && ps.maximum > 1

        call = @parent[n]
        next false if call.is_a?(Prism::CallNode) && PAIRING.include?(call.name) && !@defs[call.name]

        @names[:yielded] & OWN != 0 || (call.is_a?(Prism::CallNode) && iterated(call) & OWN != 0)
      end
    end

    # 式か引数の並びに、method_missing を持つものが来うるか
    def own?(n) = bits(n) & OWN != 0

    # `x += 1` の x に、method_missing を持つものが来うるか
    def own_target?(n) = @names[key(n)] & OWN != 0

    private

    def settle
      loop do
        before = @names.dup
        @memo = {}.compare_by_identity
        @nodes.each { |n| step(n) }
        @nodes.each { |n| back(n) }
        break if before == @names
      end
    end

    def add(key, b) = (@names[key] |= b if b != 0)

    # ローカル変数は、書いてある def（なければトップレベルやクラスの本体）ごとに区別する
    def key(n) = n.class.name.include?("::LocalVariable") ? local(n, n.name) : n.name

    def local(n, name) = [n.is_a?(Prism::DefNode) ? n : enclosing_def(n), name]

    def step(n)
      case n
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::GlobalVariableWriteNode, Prism::ConstantWriteNode, Prism::ClassVariableWriteNode,
           Prism::LocalVariableOrWriteNode, Prism::InstanceVariableOrWriteNode, Prism::GlobalVariableOrWriteNode, Prism::ConstantOrWriteNode, Prism::ClassVariableOrWriteNode,
           Prism::LocalVariableAndWriteNode, Prism::InstanceVariableAndWriteNode
        add(key(n), bits(n.value))
      when Prism::MultiWriteNode
        b = bits(n.value)
        spread = n.value.is_a?(Prism::ArrayNode) ? n.value.elements.map { bits(_1) }.reduce(0, :|) : (b.zero? ? 0 : ANY)
        walk(n).each { |t| add(key(t), spread) if t.class.name.end_with?("TargetNode") && t.respond_to?(:name) }
        walk(n).each { |t| add(:"@#{t.name.to_s.delete_suffix("=")}", spread) if t.is_a?(Prism::CallTargetNode) }
        walk(n).each { |t| into(t.receiver, spread) if t.is_a?(Prism::IndexTargetNode) || t.is_a?(Prism::CallTargetNode) }
      when Prism::DefNode
        add([:ret, n.name], [bits(n.body), *walk(n).grep(Prism::ReturnNode).map { |r| (r.arguments&.arguments || []).map { bits(_1) }.reduce(0, :|) }].reduce(0, :|))
      when Prism::OptionalParameterNode, Prism::OptionalKeywordParameterNode then add(local(n, n.name), bits(n.value))
      when Prism::BlockNode, Prism::LambdaNode
        add(:block_value, bits(n.body) | walk(n).select { _1.is_a?(Prism::NextNode) || _1.is_a?(Prism::BreakNode) }.flat_map { _1.arguments&.arguments || [] }.map { bits(_1) }.reduce(0, :|))
        call = @parent[n]
        b = @names[:yielded]
        b |= iterated(call) if call.is_a?(Prism::CallNode)
        block_parameters(n, b)
      when Prism::YieldNode then add(:yielded, args(n))
      when Prism::SuperNode
        d = enclosing_def(n)
        passed(d.name, list(n)) if d
      when Prism::CallNode then call(n)
      when Prism::IndexOrWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexAndWriteNode, Prism::CallOrWriteNode, Prism::CallOperatorWriteNode, Prism::CallAndWriteNode
        into(n.receiver, bits(n.value))
      end
    end

    # ブロックに渡る値。要素と、受け手や引数そのもの（`x.then { |y| … }`・`each_with_object(x)`・`each_slice`）
    def iterated(call)
      r, a = bits(call.receiver), args(call)
      return MissingFlow.element(r) if %i[each map select reject each_with_index filter_map find any? all? sort_by collect].include?(call.name) && a.zero?

      r | a | MissingFlow.element(r) | MissingFlow.element(a) | (%i[each_slice each_cons inject reduce each_with_object].include?(call.name) ? MissingFlow.wrap(r) : 0)
    end

    def call(n)
      a = args(n)
      into(n.receiver, @names[:block_value]) if n.block && FILLING.include?(n.name)
      return if a.zero?

      name = n.name
      passed(name == :new ? :initialize : name, list(n)) if @defs[name] || name == :new
      passed(:method_missing, [0, *list(n)]) if (n.receiver.nil? || bits(n.receiver) & OWN != 0) && missing?(n)
      add(:yielded, a) if %i[call () yield === [] instance_exec].include?(name)
      # 名前で呼ぶ形は、どの def にも渡りうる
      @defs.each_key { passed(_1, _1 == :method_missing ? list(n) : list(n).drop(1)) } if %i[send __send__ public_send].include?(name)
      add(:"@#{name.to_s.delete_suffix("=")}", a) if name.end_with?("=")
      into(n.receiver, a, GROWING.include?(name) || (name.end_with?("=") && !COMPARING.include?(name)) || (SET_FILLING.include?(name) && (@sets || !@defs[name])))
    end

    # 受け手 r の中に入れた値は、r を作っている名前のどれかから見える
    def into(r, b, grows = true)
      return if r.nil? || b.zero?

      filled(r, MissingFlow.wrap(b) | b & WITHIN, 1, grows)
    end

    # 式 r の値の中身が増えた。r を作っている名前に、増えたことを残す。level は、値そのものに足したなら 1、値のさらに中かもしれないなら 3
    #（`xs[0] << o` の xs は、どちらの配列に足したかを区別しない）。grows でなければ、中に持ちうることだけを残す
    def filled(r, b = WITHIN, level = 3, grows = true)
      return if grows && level == 1 && fresh?(r)

      walk(r).each do |x|
        more, at = x.equal?(r) ? [b, level] : [grows ? WITHIN : b, 3]
        at = 0 unless grows
        case x
        when Prism::CallNode
          @defs[x.name] ? grow([:ret, x.name], more, at) : add([:ret, x.name], more)
          grow(:"@#{x.name}", more, at) if @readers.include?(x.name)
        when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ConstantReadNode, Prism::ClassVariableReadNode then grow(key(x), more, at)
        when Prism::SelfNode then add(:self, more)
        end
      end
    end

    # 新しい値を返し、その値そのものはほかの名前から見えない式か
    def fresh?(n)
      n.is_a?(Prism::ArrayNode) || n.is_a?(Prism::HashNode) || (n.is_a?(Prism::CallNode) && !@defs[n.name] && !@readers.include?(n.name) && (PLAIN.include?(n.name) || %i[+ - * / %].include?(n.name)))
    end

    def grow(key, b, level)
      add(key, b)
      add([:grown, key], level)
    end

    def grown(key) = @names.fetch([:grown, key], 0)
    def grown?(key) = grown(key) != 0

    # 中身が増えた名前に入れた値も、同じ配列かもしれない（`ys = xs; ys << o` の xs）。名前から、入れた式にさかのぼる
    def back(n)
      case n
      when Prism::MultiWriteNode
        filled(n.value) if walk(n).any? { |t| t.class.name.end_with?("TargetNode") && t.respond_to?(:name) && grown?(t.is_a?(Prism::CallTargetNode) ? :"@#{t.name.to_s.delete_suffix("=")}" : key(t)) }
      when Prism::DefNode
        [n.body.is_a?(Prism::StatementsNode) ? n.body.body.last : n.body, *walk(n).grep(Prism::ReturnNode).filter_map { _1.arguments }].compact.each { filled(_1, WITHIN, grown([:ret, n.name])) } if grown?([:ret, n.name])
      when Prism::BlockNode, Prism::LambdaNode
        return unless n.parameters.is_a?(Prism::BlockParametersNode) && walk(n.parameters).any? { |p| p.respond_to?(:name) && p.name && grown?(local(n, p.name)) }

        call = @parent[n]
        [call.receiver, call.arguments].compact.each { filled(_1) } if call.is_a?(Prism::CallNode)
        add([:grown, :yielded], 3)
      when Prism::YieldNode then filled(n.arguments) if n.arguments && grown?(:yielded)
      when Prism::CallNode, Prism::SuperNode
        return if n.arguments.nil?

        name = n.is_a?(Prism::SuperNode) ? enclosing_def(n)&.name : n.name
        filled(n.arguments) if grown_parameter?(name == :new ? :initialize : name) || (%i[call () yield === [] instance_exec].include?(name) && grown?(:yielded)) ||
                                       (name && name.end_with?("=") && grown?(:"@#{name.to_s.delete_suffix("=")}")) ||
                                       (n.is_a?(Prism::CallNode) && n.receiver && !PLAIN.include?(name) && walk(n.receiver).any? { |x| x.class.name.match?(/Variable\w*ReadNode|ConstantReadNode/) && x.respond_to?(:name) && grown(key(x)) == 3 })
      else
        filled(n.value, WITHIN, grown(key(n))) if n.class.name.match?(/(?:Variable|Constant)(?:Or|And)?WriteNode\z/) && grown?(key(n))
      end
    end

    def grown_parameter?(name)
      (@defs[name] || []).any? { |d| d.parameters && walk(d.parameters).any? { |p| p.respond_to?(:name) && p.name && grown?(local(d, p.name)) } }
    end

    # メソッド name に、ビットが bs の引数が順に渡る（nil は `*xs`）
    def passed(name, bs)
      (@defs[name] || []).each do |d|
        ps = d.parameters
        bs = [0, *bs.drop(1)] if %i[method_missing respond_to_missing?].include?(name)
        next if ps.nil? || bs.all?(0)

        spread = bs.include?(nil)
        all = bs.map { _1 || ANY }.reduce(0, :|)
        singles = ps.requireds + ps.optionals + ps.posts
        singles.each_with_index do |p, i|
          b = spread || ps.posts.any? ? all : bs[i] || 0
          walk(p).each { |x| add(local(d, x.name), p.is_a?(Prism::MultiTargetNode) && b != 0 ? ANY : b) if x.respond_to?(:name) && x.class.name.match?(/Parameter|Target/) }
        end
        add(local(d, ps.rest.name), MissingFlow.wrap(all)) if ps.rest.respond_to?(:name) && ps.rest.name && (spread || ps.posts.any? || bs.drop(singles.size).any? { _1 != 0 })
        (ps.keywords + [ps.keyword_rest]).each { |p| add(local(d, p.name), all) if p.respond_to?(:name) && p.name }
      end
    end

    # ブロックの引数。どの値がどこに来るかは区別しない
    def block_parameters(n, b)
      ps = n.parameters
      return if ps.nil? || b.zero?
      return add([:numbered, n.node_id], b) unless ps.is_a?(Prism::BlockParametersNode)

      walk(ps).each { |p| add(local(n, p.name), p.is_a?(Prism::RestParameterNode) || p.is_a?(Prism::KeywordRestParameterNode) ? MissingFlow.wrap(b) : b) if p.respond_to?(:name) && p.name && !p.is_a?(Prism::BlockParameterNode) && p.class.name.match?(/Parameter|Target/) }
    end

    # 引数ごとのビット。`*xs` は、中に持つなら nil
    def list(n)
      (n.arguments&.arguments || []).map { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) ? (a.is_a?(Prism::SplatNode) && a.expression && bits(a.expression).zero? ? 0 : nil) : bits(a) }
    end

    def args(n)
      as = n.arguments&.arguments || []
      as.map { |a| b = a.is_a?(Prism::SplatNode) ? bits(a.expression) : bits(a); a.is_a?(Prism::SplatNode) && b != 0 ? ANY : b }.reduce(0, :|)
    end

    def value(n)
      case n
      when Prism::SelfNode then own_self?(n) ? OWN : @names[:self]
      when Prism::ConstantReadNode then (@singles.include?(n.name) ? OWN : 0) | @names[n.name]
      when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ClassVariableReadNode
        numbered(n) | @names[key(n)]
      when Prism::ItLocalVariableReadNode then numbered(n)
      when Prism::ArrayNode, Prism::HashNode, Prism::KeywordHashNode then MissingFlow.wrap(children(n)) | n.compact_child_nodes.grep(Prism::SplatNode).map { bits(_1) }.reduce(0, :|)
      when Prism::AssocNode then bits(n.key) | bits(n.value)
      when Prism::StatementsNode then bits(n.body.last)
      when Prism::ParenthesesNode, Prism::BeginNode, Prism::ProgramNode, Prism::AndNode, Prism::OrNode, Prism::ElseNode, Prism::RescueNode, Prism::RescueModifierNode, Prism::EnsureNode, Prism::ImplicitNode then children(n)
      when Prism::IfNode, Prism::UnlessNode then n.compact_child_nodes.reject { _1.equal?(n.predicate) }.map { bits(_1) }.reduce(0, :|)
      when Prism::CaseNode then (n.conditions + [n.else_clause]).compact.map { bits(_1.statements) }.reduce(0, :|)
      when Prism::CaseMatchNode then n.compact_child_nodes.map { |c| c.respond_to?(:statements) ? bits(c.statements) : 0 }.reduce(0, :|)
      when Prism::SplatNode, Prism::AssocSplatNode then bits(n.is_a?(Prism::SplatNode) ? n.expression : n.value)
      when Prism::YieldNode then @names[:block_value]
      when Prism::SuperNode, Prism::ForwardingSuperNode then (d = enclosing_def(n)) ? @names[[:ret, d.name]] : 0
      when Prism::CallNode then result(n)
      when Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefinedNode, Prism::InterpolatedStringNode,
           Prism::EmbeddedStatementsNode, Prism::InterpolatedSymbolNode, Prism::ArgumentsNode, Prism::WhenNode, Prism::InNode, Prism::WhileNode, Prism::UntilNode, Prism::ReturnNode, Prism::NextNode,
           Prism::BreakNode, Prism::InterpolatedXStringNode, Prism::InterpolatedRegularExpressionNode
        0
      else
        n.respond_to?(:value) && n.value.is_a?(Prism::Node) ? bits(n.value) | (n.respond_to?(:name) ? @names[key(n)] : (n.respond_to?(:receiver) ? MissingFlow.element(bits(n.receiver)) : 0)) : children(n)
      end
    end

    # 呼び出し n が method_missing に行きうるか。受け手なしの呼び出しは、Kernel の private なメソッド（`puts` など）に先に行く
    def missing?(n) = @stub[n.name] && !(n.receiver.nil? && Object.private_method_defined?(n.name))

    def children(n) = n.compact_child_nodes.map { bits(_1) }.reduce(0, :|)

    def result(n)
      r, a, name = bits(n.receiver), args(n), n.name
      out = @defs[name] ? @names[[:ret, name]] : 0
      out |= @names[:"@#{name}"] if @readers.include?(name)
      out |= @names[[:ret, name]]
      out |= @names[[:ret, :method_missing]] if missing?(n)
      out |= @names[:block_value] if %i[call () yield [] === then tap instance_exec].include?(name)
      out |= @names.sum { |k, v| k.is_a?(Array) && k[0] == :ret ? v : 0 }.zero? ? 0 : ANY if %i[send __send__ public_send].include?(name)
      return out | OWN if name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && @family.include?(n.receiver.name)
      return out | OWN if name == :new && !(n.receiver.is_a?(Prism::ConstantReadNode))
      return out | MissingFlow.wrap(a) | a & WITHIN if name == :new
      return out | (@singles.empty? ? 0 : OWN) if name == :class
      return out if PLAIN.include?(name)
      # 中に持つものがない受け手のメソッドは、このファイルの def か attr_reader
      return out if r & WITHIN == 0 && (@defs[name] || @readers.include?(name)) && BUILTIN_CLASSES.none? { _1.method_defined?(name) }

      b = r | a | (n.block.is_a?(Prism::BlockNode) ? bits(n.block.body) : 0)
      return out if b.zero?

      inner = n.block.is_a?(Prism::BlockNode) ? bits(n.block.body) : 0
      return out | b if %i[freeze dup clone].include?(name)
      return out | MissingFlow.element(r) | a | inner if ELEMENT.include?(name) && arguments_plain?(n) || (name == :[] && arguments_plain?(n))
      return out | r & WITHIN | MissingFlow.wrap(a) if %i[<< push append unshift].include?(name)
      return out | r & WITHIN | MissingFlow.wrap(inner) if KEEP.include?(name) && a.zero? && !%i[group_by partition each_slice each_cons with_index].include?(name)

      out | (r & OWN == 0 && KEEP.include?(name) ? WITHIN : ANY)
    end

    # `xs[1]`・`xs.first` のように、要素を1つだけ返すとわかる引数
    def arguments_plain?(n)
      as = n.arguments&.arguments || []
      %i[first last shift pop sample].include?(n.name) ? as.empty? : as.size == 1 && [Prism::IntegerNode, Prism::SymbolNode, Prism::StringNode, Prism::LocalVariableReadNode].any? { as[0].is_a?(_1) } || (n.name != :[] && as.size <= 1)
    end

    def numbered(n)
      b = @parent[n]
      b = @parent[b] until b.nil? || ((b.is_a?(Prism::BlockNode) || b.is_a?(Prism::LambdaNode)) && (n.is_a?(Prism::ItLocalVariableReadNode) || n.name.match?(/\A_[1-9]\z/)))
      b ? @names[[:numbered, b.node_id]] : 0
    end

    # 書いてあるところの self が、method_missing を持つものでありうるか
    def own_self?(n)
      d = enclosing_def(n)
      s = n
      s = @parent[s] until s.nil? || s.is_a?(Prism::ClassNode) || s.is_a?(Prism::ModuleNode)
      return false if s.nil?

      single = d.nil? || !d.receiver.nil? || @parent[@parent[d]].is_a?(Prism::SingletonClassNode)
      (single ? @singles : @family).include?(s.name)
    end

    def enclosing_def(n)
      n = @parent[n]
      n = @parent[n] until n.nil? || n.is_a?(Prism::DefNode)
      n
    end

    def walk(n)
      out = [n]
      i = 0
      while i < out.size
        out.concat(out[i].compact_child_nodes)
        i += 1
      end
      out
    end

    # 値 n（ビットは b）が、暗黙の変換を問い合わせないところにあるか
    def safe?(n, b)
      up = @parent[n]
      case up
      when nil, Prism::StatementsNode, Prism::ParenthesesNode, Prism::IfNode, Prism::UnlessNode, Prism::ElseNode, Prism::AndNode, Prism::OrNode, Prism::BeginNode, Prism::EnsureNode, Prism::RescueNode,
           Prism::RescueModifierNode, Prism::EmbeddedStatementsNode, Prism::ArrayNode, Prism::AssocNode, Prism::HashNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode,
           Prism::SingletonClassNode, Prism::OptionalParameterNode, Prism::OptionalKeywordParameterNode, Prism::WhileNode, Prism::UntilNode, Prism::DefinedNode, Prism::ProgramNode, Prism::ImplicitNode, Prism::ParametersNode,
           Prism::KeywordHashNode, Prism::WhenNode, Prism::ConstantPathNode
        !up.is_a?(Prism::WhenNode) || up.statements.equal?(n)
      when Prism::CallNode then n.equal?(up.receiver) ? b & WITHIN == 0 || !CONVERTING.include?(up.name) || (COMPARING.include?(up.name) && !@asks) : true
      when Prism::ArgumentsNode then argument?(n, b, @parent[up])
      when Prism::SplatNode then b & OWN == 0
      when Prism::AssocSplatNode then b & OWN == 0
      when Prism::CaseNode then n.equal?(up.predicate) && up.conditions.all? { |w| w.is_a?(Prism::WhenNode) && w.conditions.all? { |c| plain_case?(c) } } || !n.equal?(up.predicate)
      when Prism::MultiWriteNode then b & OWN == 0 || n.is_a?(Prism::ArrayNode)
      when Prism::ForwardingSuperNode, Prism::SuperNode then true
      else
        up.class.name.match?(/(?:Variable|Constant)(?:Or|And)?WriteNode\z/) || up.class.name.match?(/::(?:Index|Call)OrWriteNode\z/)
      end
    end

    def plain_case?(c)
      [Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SymbolNode, Prism::IntegerNode].any? { c.is_a?(_1) } || (c.is_a?(Prism::ConstantReadNode))
    end

    def argument?(n, b, call)
      return true if call.is_a?(Prism::YieldNode) || call.is_a?(Prism::ReturnNode) || call.is_a?(Prism::NextNode) || call.is_a?(Prism::BreakNode)
      return call.arguments.arguments.size == 1 || true if call.is_a?(Prism::SuperNode)
      return false unless call.is_a?(Prism::CallNode)

      name = call.name
      # `3 < o`・`1 + o` は、o に coerce を尋ねる
      return false if COERCING.include?(name) && b & OWN != 0 && bits(call.receiver) & OWN == 0
      # 受け手が文字列なら to_str、配列の fetch なら to_int を尋ねる
      return false if !@defs[name] && ASKING.include?(name) && b & OWN != 0 && !holder?(call.receiver, name)
      return true if @defs[name] || STORING.include?(name) || missing?(call) && (call.receiver.nil? || bits(call.receiver) & OWN != 0) || (name == :new && call.receiver.is_a?(Prism::ConstantReadNode))
      return true if COMPARING.include?(name) && !@asks
      return true if %i[call () send __send__ public_send instance_exec tap then].include?(name)
      return true if name == :[]= && call.arguments.arguments.last.equal?(n)
      return true if name.end_with?("=") && name.match?(/\A[a-z_]/)

      %i[print].include?(name) && b & WITHIN == 0
    end

    # 配列か Hash とわかる受け手か（fetch では Hash だけ）
    def holder?(r, name) = r.is_a?(Prism::HashNode) || (name != :fetch && (r.is_a?(Prism::ArrayNode) || bits(r) != 0))

    def splits?(ps)
      return false if ps.nil?

      all = ps.requireds + ps.optionals + ps.posts
      all.size > 1 || all.any?(Prism::MultiTargetNode) || (!ps.rest.nil? && !all.empty?) || ps.rest.is_a?(Prism::ImplicitRestNode)
    end
  end
end
