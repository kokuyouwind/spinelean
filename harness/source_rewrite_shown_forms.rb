# frozen_string_literal: true

module SourceRewrite
  # 値の表示とクラスの名前を、後の段がそのまま置き換えられる形にする（docs/decisions/2026-12-25-constant-blocks.md）。
  #
  #   puts k, k.up          (t = k; u = k.up; puts(t, u))        （後の引数が、前の引数の表示を変えうるとき）
  #   xs.map(&:class)       xs.map { |x| x.class }
  #
  # `puts a, b` は、引数を全部評価してから文字列にする。後の段は引数を1つずつ文字列に置き換えるので、ここで先に変数へ入れる。
  # 書き換えが足したクラスの名前は、後の段が `x.class` と書いたところで戻す。
  # 後の段がどの引数も置き換えなかったものは、最後に ShownBackPass が元の1行に戻す。
  class ShownFormPass < Pass
    SHOWN = "#{PREFIX}shown_"
    # ブロックに値を1つずつ渡すもの
    ONE_BY_ONE = %i[map collect group_by each sort_by min_by max_by uniq filter_map flat_map to_h sum count tally_by partition all? any? none? select filter reject find then yield_self].freeze
    PAIRS = /with_index|with_object|each_pair|\Achunk_while\z|\Aslice_when\z|\Aeach_entry\z|\A(?:to_enum|enum_for|each_cons|each_slice)\z/
    NAMES = %i[puts print p pp printf format sprintf].freeze
    # 何も変えず、ブロックや Proc も呼ばない組み込みのメソッド。ほかの名前（既定のブロックが動きうる `[]` も）は、どれも値を変えうるとみなす
    QUIET = %i[class superclass size length == != < <= > >= <=> ! + - * / % ** -@ +@ & | ^ ~ is_a? kind_of? instance_of? nil? empty? equal? frozen? respond_to?
               to_i to_f to_s inspect hash object_id even? odd? zero? positive? negative? abs succ pred ord chr upcase downcase capitalize swapcase reverse strip chomp name message cause keys values key? new join raise block_given? __sr_out_of_model].freeze
    # 渡したブロックを、受け手の中身に1つずつ動かすだけのもの。ブロックの中身は別に調べる
    WALKS = %i[map collect select filter reject find_all filter_map each_with_index with_index all? any? none? find detect sum count partition].freeze
    PLAIN_WALKS = %i[map first last min max sort to_a include?].freeze
    # 組み込みの操作が中で呼ぶメソッド。このファイルのものが値を変えうるなら、QUIET のものも値を変えうる
    IMPLICIT = %i[to_s inspect == != eql? equal? hash <=> coerce to_str to_ary to_proc each respond_to? respond_to_missing? method_missing const_missing === !].freeze
    # 動かしても値を変えないノード。`yield` が動かすブロックは、呼ぶ側で調べる。ローカル変数に入れ直しても、前に評価した値は変わらない
    STILL = /::(?:Integer|Float|Rational|Imaginary|String|Symbol|Nil|True|False|Self|Array|Hash|Assoc|Range|RegularExpression|Interpolated(?:String|Symbol|RegularExpression)|EmbeddedStatements|
              Statements|Parentheses|Arguments|LocalVariable(?:Read|Write|Target)|InstanceVariableRead|ClassVariableRead|GlobalVariableRead|ConstantRead|ConstantPath|
              And|Or|If|Unless|Else|Return|Defined|SourceLine|While|Until|Break|Next|Yield|Block|BlockParameters|Parameters|MultiTarget|(?:Required|Optional|Rest)(?:Keyword)?Parameter|KeywordHash|Begin|Rescue|Ensure|RescueModifier)Node\z/x
    # 名前からは本体のわからないメソッドを作るもの
    MAKERS = %i[alias_method define_method define_singleton_method def_delegator def_delegators].freeze
    # 新しい値か、変わらない値を返すもの
    FRESH = %i[class superclass size length count == != is_a? kind_of? instance_of? respond_to? nil? empty? include? to_i to_f inspect hash object_id].freeze
    LITERALS = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::InterpolatedStringNode].freeze

    private

    def plan
      @nodes.grep(Prism::CallNode).each do |n|
        if NAMES.include?(n.name) then order(n)
        elsif ONE_BY_ONE.include?(n.name) then class_block(n)
        end
      end
    end

    # `xs.map(&:class)`
    def class_block(n)
      b = n.block
      return unless b.is_a?(Prism::BlockArgumentNode) && b.expression.is_a?(Prism::SymbolNode) && b.expression.unescaped == "class" && n.receiver && n.arguments.nil?
      return if defs.key?(n.name) || (n.receiver.is_a?(Prism::CallNode) && n.receiver.name.match?(PAIRS)) || heredocs_in?(n) || many_yielded?

      v = temp
      @edits[n] = -> { "#{text(n.receiver)}#{n.call_operator}#{n.name} { |#{v}| #{v}.class }" }
    end

    # 値を1つずつ渡すのではない each を持つ Enumerable のクラスがあるか。CRuby の map は、1つ目に、2つ目からを引数として class を呼ぶ
    def many_yielded?
      code.match?(/\bEnumerable\b/n) && @nodes.any? do |y|
        next false unless y.is_a?(Prism::YieldNode) || (y.is_a?(Prism::CallNode) && %i[call yield ()].include?(y.name))

        as = y.arguments&.arguments || []
        as.size != 1 || as.any?(Prism::SplatNode)
      end
    end

    def order(n)
      as = n.arguments&.arguments || []
      return if as.size < 2 || n.block || n.safe_navigation? || as.none? { |a| changes?(a) } || defs.key?(n.name)
      return unless n.receiver.nil? || n.receiver.is_a?(Prism::GlobalVariableReadNode) || n.receiver.is_a?(Prism::ConstantReadNode)
      return if as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } } || heredocs_in?(n)
      return if as.each_index.none? { |i| changes?(as[i]) && as[0...i].any? { |a| !fixed?(a) } }
      # クラスの本体の変数は読めない
      return if [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { |k| enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).is_a?(k) }

      @edits[n] = lambda do
        ts = as.map { |a| a if LITERALS.include?(a.class) && !a.is_a?(Prism::InterpolatedStringNode) }.map { |a| a ? nil : "#{SHOWN}#{@shown = @shown.to_i + 1}" }
        "(#{ts.zip(as).filter_map { |t, a| "#{t} = (#{text(a)})" if t }.join("; ")}; #{"#{text(n.receiver)}." if n.receiver}#{n.name}(#{ts.zip(as).map { |t, a| t || text(a) }.join(", ")}))"
      end
    end

    def defs = @defs ||= @nodes.grep(Prism::DefNode).group_by(&:name)

    def fixed?(a)
      return true if LITERALS.include?(a.class)
      return a.receiver && FRESH.include?(a.name) && !method_names.include?(a.name) if a.is_a?(Prism::CallNode)

      a.is_a?(Prism::ConstantReadNode) && @nodes.none? { |x| x.respond_to?(:name) && x.name == a.name && x.class.name.match?(/Constant\w*(?:Write|Target)/) }
    end

    def changes?(n) = [n, *descendants(n)].any? { |x| change?(x, louds) }

    # x が、値を変えうるか。louds は、値を変えうるこのファイルのメソッドの名前
    def change?(x, louds)
      case x
      when Prism::CallNode then call_change?(x, louds)
      # 上のクラスの同じ名前のメソッドは、このファイルのものなら別に調べる
      when Prism::SuperNode, Prism::ForwardingSuperNode then !(d = enclosing(x, Prism::DefNode)) || (d.name != :initialize && !QUIET.include?(d.name)) || x.block
      # `&:odd?` は、渡す先の呼び出しで調べる
      when Prism::BlockArgumentNode then false
      when Prism::LocalVariableOperatorWriteNode then !QUIET.include?(x.binary_operator)
      else !x.class.name.match?(STILL) || (x.class.name.include?("Interpolated") && implicit?(louds))
      end
    end

    # 組み込みの操作が中で呼びうるメソッドに、値を変えうるものがあるか
    def implicit?(louds) = IMPLICIT.any? { |name| loud?(name, louds) && !(defs.key?(name) && defs[name].all? { |d| struct_base?(d) }) }

    # StructBasePass が足した定義か。中では、メンバーの inspect などを呼ぶだけ
    def struct_base?(d) = enclosing(d, Prism::ClassNode)&.name&.match?(/\AStruct__sr_base\z|__sr_members\z/)

    def call_change?(x, louds)
      name = x.name == :new ? :initialize : x.name
      return true if x.name == :new && method_names.include?(:new) || implicit?(louds)
      return loud?(name, louds) || x.block.is_a?(Prism::BlockArgumentNode) if defs.key?(name) || method_names.include?(name)

      return looked_up_code? if name == :[] && x.block.nil?
      return walk_changes?(x) if x.block ? WALKS.include?(name) : PLAIN_WALKS.include?(name)

      !x.block.nil? || !QUIET.include?(x.name)
    end

    # `xs.map { … }` か、`xs.map(&:odd?)`。Enumerator は、作ったときのブロックも動かす
    def walk_changes?(x)
      b = x.block
      return true if b.is_a?(Prism::BlockArgumentNode) && !(b.expression.is_a?(Prism::SymbolNode) && QUIET.include?(name = b.expression.unescaped.to_sym) && !method_names.include?(name))

      @walks_on_code = walks_on_code? if @walks_on_code.nil?
      @walks_on_code
    end

    # `y << v` のほかに値を変えるもののある Enumerator・Generator や、名前で呼ぶメソッドの Enumerator があるか
    def walks_on_code?
      return true if code.match?(/\b(?:to_enum|enum_for|lazy|Generator|Fiber)\b|\b(?:Enumerator|Stored)__sr|\bEnumerator\b(?!\.new \{ \|y\|)/n)

      @nodes.of(Prism::CallNode).select { |n| n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Enumerator }.any? do |n|
        descendants(n.block).any? do |x|
          next if x.is_a?(Prism::CallNode) && ((%i[<< yield].include?(x.name) && x.receiver.is_a?(Prism::LocalVariableReadNode) && x.receiver.name == :y) || (x.name == :loop && x.receiver.nil? && !method_names.include?(:loop)))

          change?(x, defs.keys)
        end
      end
    end

    # このファイルの name が、値を変えうるか。def でも attr_reader でもないもの（alias・define_method など）は、本体を調べない
    def loud?(name, louds) = louds.include?(name) || (method_names.include?(name) && !named_plainly?(name))

    def named_plainly?(name)
      @makers ||= @nodes.of(Prism::CallNode, Prism::AliasMethodNode).flat_map do |n|
        next [n.new_name] if n.is_a?(Prism::AliasMethodNode)

        MAKERS.include?(n.name) ? n.arguments&.arguments.to_a : []
      end.map { |x| x.respond_to?(:unescaped) ? x.unescaped.b.to_sym : nil }
      !@makers.include?(name) && !@makers.include?(nil)
    end

    # `x[k]` が、Proc か、既定のブロックを持つ Hash を動かしうるか
    def looked_up_code?
      @looked_up_code = code.match?(/\b(?:Hash|default_proc|proc|Proc|lambda|method|to_proc|curry)\b|->|\.\s*class\s*\.\s*new\b/n) if @looked_up_code.nil?
      @looked_up_code
    end

    # 何かを変えうるメソッドの名前。呼び合うものがあるので、増えなくなるまでくり返す
    def louds
      return @louds if @louds

      found = []
      loop do
        more = defs.keys.reject { |name| found.include?(name) || defs[name].none? { |d| changed_in?(d, name, found) } }
        return @louds = found if more.empty?

        found += more
      end
    end

    # initialize が自分の `@x` に入れるのは、新しいオブジェクトを変えるだけ
    def changed_in?(d, name, found)
      descendants(d).any? { |x| !x.equal?(d) && !(name == :initialize && x.is_a?(Prism::InstanceVariableWriteNode)) && change?(x, found) }
    end
  end

  # `(t = a; u = b; puts(t, u))` のまま残ったものを `puts(a, b)` に戻す。引数は、どちらでも同じ順に評価する
  class ShownBackPass < Pass
    private

    def plan
      return unless @src.include?(ShownFormPass::SHOWN)

      @nodes.grep(Prism::ParenthesesNode).each do |n|
        *writes, call = n.body.is_a?(Prism::StatementsNode) ? n.body.body : []
        next unless writes.any? && writes.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && w.name.start_with?(ShownFormPass::SHOWN) } && call.is_a?(Prism::CallNode)

        as = call.arguments&.arguments || []
        next unless as.grep(Prism::LocalVariableReadNode).map(&:name) == writes.map(&:name) && as.all? { |a| a.is_a?(Prism::LocalVariableReadNode) || ShownFormPass::LITERALS.include?(a.class) }

        values = writes.to_h { |w| [w.name, w.value] }
        @edits[n] = lambda do
          shown = as.map { |a| a.is_a?(Prism::LocalVariableReadNode) ? bare(values[a.name]) : text(a) }
          "#{"#{text(call.receiver)}." if call.receiver}#{call.name}(#{shown.join(", ")})"
        end
      end
    end

    # 前の段が付けた `( … )` を外す。中が1つの式のときだけ
    PLAIN = [Prism::CallNode, Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::ConstantReadNode, Prism::ArrayNode, Prism::SelfNode, Prism::InterpolatedStringNode].freeze

    def bare(x)
      return text(x) unless x.is_a?(Prism::ParenthesesNode) && x.body.is_a?(Prism::StatementsNode) && x.body.body.size == 1 && PLAIN.include?(x.body.body[0].class)

      text(x.body.body[0])
    end
  end
end
