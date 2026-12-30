# frozen_string_literal: true

require_relative "source_rewrite_generators"

module SourceRewrite
  # `to_enum(:m, …)`・`enum_for(:m, …)`（docs/decisions/2026-12-24-to-enum.md）。
  #
  # 意味論の Enumerator が回せるのは、受け手の `each` か、組み込みのメソッドだけ。そこで、このファイルのメソッド m を回すものは、
  # m を呼ぶ `each` を持つクラスを作り、そのオブジェクトの Enumerator にする（GeneratorPass と同じ形）。
  #
  #   def walk(k); return to_enum(:walk, k) unless block_given?; …; end
  #   → class Enumerator__sr_1; def initialize(r, a1); @r = r; @a1 = a1; end; def each; @r.walk(@a1) { |a| yield(a) }; end; end
  #     … return Enumerator__sr_1.new(self, k).to_enum(:each) unless block_given? …
  #
  # 組み込みの値の `xs.to_enum(:map)` は、ブロックのない `xs.map` と同じ（違うのは size だけ）。受け手のクラスが文面から決まらなければ、
  # 動かすときに分ける関数を呼ぶ。どちらでもない値なら、意味論の対象外で止まる。
  class EnumForPass < GeneratorPass
    NAMES = %i[to_enum enum_for].freeze
    ITERATORS = %i[each map collect flat_map select filter find_all reject filter_map each_with_index each_slice each_cons each_with_object reverse_each].freeze
    # ブロックなしで呼ぶと、そのメソッドの Enumerator を返すもの（受け手のクラスごと）
    BLOCKLESS = { Array: ITERATORS + %i[combination permutation], Hash: ITERATORS - %i[reverse_each], Range: ITERATORS, String: %i[each_char each_byte each_line],
                  Integer: %i[times upto downto] }.freeze
    # Enumerable のメソッドで、値を1つずつ（each_with_index・each_with_object は2つずつ）渡すもの
    ENUMERABLES = (ITERATORS + %i[each_entry min_by max_by sort_by group_by partition]).freeze
    # 渡された `&b` を、値の数を変えずに呼ぶメソッドと、その数。Hash では数が違うもの（HASHY）は、Hash を使わないファイルだけ
    FORWARDS = { each: 1, map: 1, collect: 1, flat_map: 1, filter_map: 1, reverse_each: 1, each_slice: 1, each_cons: 1, times: 1, upto: 1, downto: 1, each_char: 1, each_byte: 1,
                 each_with_index: 2, select: 1, filter: 1, reject: 1 }.freeze
    HASHY = %i[select filter reject].freeze
    # self が、書いたところのクラスのオブジェクトでなくなる
    MOVED = /\b(?:instance_eval|instance_exec|class_eval|module_eval|class_exec|define_method|define_singleton_method|method_missing|refine|undef_method|remove_method|undef)\b/n

    # to_enum で Enumerator を受け手にする形は、意味論の対象外で止まる（explicit）
    UNPACKED = /\b(?:lazy|next_values|peek_values|method)\b/n

    Target = Struct.new(:node, :name, :args, :keys, :size)

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| NAMES.include?(n.name) && !made?(n) && !n.receiver&.slice&.start_with?(CLASS) }
      return if calls.empty? || code.match?(REFLECT) || code.match?(MOVED) || @src.include?("BasicObject") || reopened? || passes_to_each?
      return if @nodes.grep(Prism::DefNode).any? { |n| (NAMES + [:yield]).include?(n.name) }
      # Enumerator の rewind は、受け手に rewind があれば呼ぶ
      return if code.match?(/(?:\bdef\s+(?:\w+\.)?|:|\balias\s+)rewind\b/n)

      @external = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, EXTERNAL) }
      @asks_size = code.match?(/(?:\.\s*|&:|:)size\b/n)
      @pushes = {}.compare_by_identity
      @yielding = {}
      defs = calls.filter_map { |n| enumerator(n) }
      prepend_definitions { defs.join } unless defs.empty?
    end

    # ほかの書き換えが作ったクラスの `K__sr_f.new(…).to_enum(:each)`。このまま読める
    def made?(n) = n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :new && n.receiver.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.receiver.name.to_s.include?(PREFIX)

    def block_name(d) = d.parameters&.block.is_a?(Prism::BlockParameterNode) ? d.parameters.block.name : nil

    # 呼び出し n を書き換え、足す定義の文面を返す。書き換えられなければ nil
    def enumerator(n)
      t = target(n)
      raise GiveUp if t.size && @asks_size

      n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) ? own(t) : explicit(t)
    rescue GiveUp
      @edits.delete(n)
      nil
    end

    def target(n)
      raise GiveUp if n.safe_navigation? || n.block.is_a?(Prism::BlockArgumentNode) || heredocs_in?(n)

      as = arguments(n)
      keys = as.last.is_a?(Prism::KeywordHashNode) ? as.last.elements : []
      as = as[0...-1] unless keys.empty?
      raise GiveUp if as.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || a.is_a?(Prism::KeywordHashNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) }
      raise GiveUp unless keys.all? { |k| k.is_a?(Prism::AssocNode) && k.key.is_a?(Prism::SymbolNode) }

      Target.new(n, as.empty? ? :each : method_name(as[0]), as.drop(1), keys, !n.block.nil?)
    end

    # はじめの引数に書いた、メソッドの名前
    def method_name(a)
      a = a.left if a.is_a?(Prism::OrNode) && method_call?(a.left)
      return a.unescaped.to_sym if a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)
      raise GiveUp unless method_call?(a) && (d = enclosing(a, Prism::DefNode))

      d.name
    end

    def method_call?(a) = a.is_a?(Prism::CallNode) && a.name == :__method__ && a.receiver.nil?

    # --- 受け手が self ---

    def own(t)
      d = enclosing(t.node, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode)
      at = d.is_a?(Prism::DefNode) ? container(d) : d
      if at.nil? || at.is_a?(Prism::ProgramNode)
        raise GiveUp if t.name == :each || t.name == :each_with_index

        defs = defs_of(t.name).select { |x| container(x).is_a?(Prism::ProgramNode) }
        raise GiveUp if defs.size != 1

        return wrapper(t, defs, nil, nil)
      end
      raise GiveUp unless d.is_a?(Prism::DefNode)
      return class_function(t, d, at) if at.is_a?(Prism::SingletonClassNode) || d.receiver

      near = defs_of(t.name).select { |x| ancestors(at).include?(container(x)) }
      if near.empty?
        # 開き直した組み込みのクラスの中の、組み込みのメソッド（`class Integer; def ticks = to_enum(:times); end`）
        return explicit(t) if at.is_a?(Prism::ClassNode) && BLOCKLESS.key?(at.constant_path.slice.to_sym) && defs_of(t.name).empty?

        raise GiveUp unless at.is_a?(Prism::ClassNode) && enumerable?(at)

        return wrapper(t, defs_of(:each), "self", "@#{PREFIX}r", count: enumerable_count(t))
      end
      wrapper(t, defs_of(t.name), "self", "@#{PREFIX}r")
    end

    # ファイルのクラスが Enumerable からもらうメソッドが、ブロックに渡す値の数（each が値を1つずつ渡すとき）
    def enumerable_count(t)
      raise GiveUp if t.name == :each || !ENUMERABLES.include?(t.name) || !t.keys.empty? || paired_each?

      FORWARDS[t.name] || (t.name == :each_with_object ? 2 : 1)
    end

    # クラスの関数の self は、継承されていなければこのクラス
    def class_function(t, d, at)
      c = at.is_a?(Prism::SingletonClassNode) ? enclosing(at, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode) : at
      raise GiveUp unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && !inherited?(c.name)
      raise GiveUp unless d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode)

      defs = @nodes.grep(Prism::DefNode).select { |x| x.name == t.name && enclosing(x, Prism::ClassNode, Prism::ModuleNode).equal?(c) && class_function?(x) }
      raise GiveUp unless defs.size == 1

      wrapper(t, defs, nil, c.name.to_s)
    end

    def class_function?(d) = d.receiver.is_a?(Prism::SelfNode) || enclosing(d, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode)

    # def の置き場所。クラスの本体・Struct.new などのブロック・トップレベルのどれか
    def container(d) = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ProgramNode)

    # オブジェクトのメソッド name の定義
    def defs_of(name) = @nodes.grep(Prism::DefNode).select { |d| d.name == name && d.receiver.nil? && !container(d).is_a?(Prism::SingletonClassNode) }

    # クラス・モジュール c と、このファイルに書いた親とモジュール
    def ancestors(c, seen = [])
      return seen if seen.any? { _1.equal?(c) }

      seen += [c]
      return seen if c.is_a?(Prism::BlockNode)

      names = included(c)
      names << c.superclass.name if c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode)
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |k| (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && names.include?(k.name) }.each { |k| seen = ancestors(k, seen) }
      seen
    end

    def included(c)
      stmts = c.body.is_a?(Prism::StatementsNode) ? c.body.body : []
      stmts.select { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[include prepend].include?(s.name) }.flat_map { arguments(_1) }.grep(Prism::ConstantReadNode).map(&:name)
    end

    def enumerable?(c) = ancestors(c).any? { |k| !k.is_a?(Prism::BlockNode) && included(k).include?(:Enumerable) }

    # --- 受け手が式 ---

    def explicit(t)
      raise GiveUp if t.args.any?(Prism::SplatNode)

      defs = defs_of(t.name).reject { |d| later?(container(d), t.node) }
      owners = defs.map { container(_1) }
      raise GiveUp unless owners.all? { |c| c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) }

      kinds = BLOCKLESS.select { |_, names| names.include?(t.name) }.keys
      check = argument_check(t)
      kinds = [] if @asks_size || !t.keys.empty? || check.nil?
      mixed = t.name == :each ? [] : @nodes.grep(Prism::ClassNode).select { |c| enumerable?(c) && c.constant_path.is_a?(Prism::ConstantReadNode) && !later?(c, t.node) }.map(&:name).uniq - owners.map(&:name)
      mixed = [] unless ENUMERABLES.include?(t.name)
      raise GiveUp if defs.empty? && kinds.empty? && mixed.empty?

      f = "#{PREFIX}enum_#{@counter.n += 1}"
      made = defs.empty? ? "" : wrapper(t, defs, "r", "@#{PREFIX}r", inside: true)
      new = @made
      made += wrapper(t, defs_of(:each), "r", "@#{PREFIX}r", inside: true, count: enumerable_count(t)) unless mixed.empty?
      params = ["r", *names(t)]
      call = "r.#{t.name}#{"(#{names(t).join(", ")})" unless t.args.empty?}"
      asks = ->(cs) { cs.map { |c| "r.is_a?(#{c})" }.join(" || ") }
      body = "#{PREFIX}out_of_model(\"to_enum of this value\")"
      body = "if (#{asks.(kinds)})#{check} then #{call} else #{body} end" unless kinds.empty?
      body = "if #{asks.(mixed)} then #{@made} else #{body} end" unless mixed.empty?
      body = "if #{asks.(owners.map(&:name).uniq)} then #{new} else #{body} end" unless defs.empty?
      @edits[t.node] = -> { "#{f}(#{[t.node.receiver ? text(t.node.receiver) : "self", *values(t)].join(", ")})" }
      "#{made}def #{f}(#{params.join(", ")}); #{body}; end; ".b
    end

    # 組み込みのメソッドを、ブロックなしで先に呼んでよい引数かを調べる条件。数が合わなければ nil。
    # to_enum は引数を調べず、間違った引数の例外は回すときに起こる
    def argument_check(t)
      case t.name
      when :each_slice, :each_cons then " && a1.is_a?(Integer) && a1 > 0 && a1 < 4611686018427387904" if t.args.size == 1
      when :upto, :downto then " && a1.is_a?(Integer)" if t.args.size == 1
      when :combination, :permutation then " && a1.is_a?(Integer) && a1.abs < 4611686018427387904" if t.args.size == 1
      when :each_with_object then "" if t.args.size == 1
      when :each_line then t.args.size == 1 ? " && a1.is_a?(String)" : ("" if t.args.empty?)
      else "" if t.args.empty?
      end
    end

    # 式 n を動かすときには、まだ定義されていないクラスか
    def later?(c, n) = c.location.start_offset > n.location.start_offset && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).nil?

    # --- each に m を呼ばせるクラス ---

    def names(t) = (1..t.args.size + t.keys.size).map { "a#{_1}" }

    def values(t) = t.args.map { |a| a.is_a?(Prism::SplatNode) ? "[#{text(a)}]" : text(a) } + t.keys.map { |k| value_text(k) }

    # recv は to_enum を呼ぶところでの受け手の文面、held は `each` の中での受け手の文面（どちらもなければトップレベルのメソッド）
    def wrapper(t, defs, recv, held, inside: false, count: nil)
      raise GiveUp if defs.empty? || defs.any? { |d| hidden?(d) }
      raise GiveUp if @external && !beside_next?(t.node) && !(defs.all? { |d| repeats?(d) } && no_outer_mutation?([]) && fixed_ivars?)

      raise GiveUp if defs.any? { |d| answers_seen?(d) } && !answered?(t) && collects?

      count ||= count_of(defs) or return unwalked(t, recv, inside)
      raise GiveUp if count != 1 && count != 2 && !packs_same?

      # yield に直せない `&b` のメソッドには、受け取ったブロックをそのまま渡す（ブロックが Proc になり、その中からは yield できない）
      forward = !yielding!(t.name)
      raise GiveUp if forward && count > 2

      cls = "#{CLASS}#{@counter.n += 1}"
      ivars = [*("#{PREFIX}r" if recv), *names(t)]
      list = t.args.each_with_index.map { |a, i| "#{"*" if a.is_a?(Prism::SplatNode)}@a#{i + 1}" } + t.keys.each_with_index.map { |k, i| "#{text(k.key)} @a#{t.args.size + i + 1}" }
      block = ["{ yield(nil) }", "{ |a| yield(a) }", "{ |a, b| yield(a, b) }"][count] || (1..count).map { "b#{_1}" }.join(", ").then { "{ |#{_1}| yield([#{_1}]) }" }
      name = count == 2 ? "each_with_index" : "each"
      init = ivars.empty? ? "" : "def initialize(#{ivars.join(", ")}); #{ivars.map { "@#{_1} = #{_1}" }.join("; ")}; end; "
      make = ->(args) { "#{cls}.new#{"(#{args.join(", ")})" unless args.empty?}.#{to_enum(name)}" }
      if inside then @made = make.(ivars.drop(1).unshift("r"))
      else @edits[t.node] = -> { make.([*recv, *values(t)]) }
      end
      "class #{cls}; #{init}def #{name}#{"(&b)" if forward}; #{"#{held}." if held}#{t.name}(#{[*list, *("&b" if forward)].join(", ")})#{" #{block}" unless forward}; end; end; ".b
    end

    # defs がブロックに渡す値の数。文面から決まらなければ nil
    def count_of(defs)
      counts = defs.flat_map { |d| yields(d) }.uniq
      counts.size > 1 ? nil : counts[0] || 1
    rescue GiveUp
      nil
    end

    # 渡す値の数がわからない Enumerator。クラスを聞くだけなら回さないので、回したときに止める
    def unwalked(t, recv, inside)
      cls = "#{CLASS}#{@counter.n += 1}"
      made = "#{cls}.new.#{to_enum("each")}"
      if inside then @made = made
      else
        # 引数を計算する順は変えない
        @edits[t.node] = -> { (args = [*recv, *values(t)]).empty? ? made : "([#{args.join(", ")}]; #{made})" }
      end
      "class #{cls}; def each = #{PREFIX}out_of_model(\"an Enumerator of a method that passes its block on\"); end; ".b
    end

    # `&b` を受け取るメソッド name を、`yield` で渡すメソッドに直す。直せたか、もともと `&b` がなければ true
    #
    #   def walk(&b); return … unless b; @xs.each(&b); b.call(0); end → def walk; return … unless block_given?; @xs.each { |a| yield(a) }; yield(0); end
    def yielding!(name)
      return @yielding[name] if @yielding.key?(name)
      return @yielding[name] = true if defs_of(name).none? { |d| block_name(d) }

      names = [name]
      loop do
        more = names.flat_map { |m| takers(m) + senders(m) }.uniq - names - @yielding.select { |_, done| done }.keys
        break if more.empty?

        names += more
      end
      edits = names.flat_map { |m| defs_of(m) }.select { |d| block_name(d) }.flat_map { |d| yield_edits(d, names) }
      edits.each { |n, text| @edits[n] ||= text }
      names.each { @yielding[_1] = true }
      true
    rescue GiveUp
      @yielding[name] = false
    end

    # メソッド name が、`&b` か、b を使うブロックを渡す、このファイルの `&b` を受け取るメソッド
    def takers(name)
      defs_of(name).flat_map do |d|
        reads(d).flat_map do |r|
          out = []
          up = r
          until up.equal?(d)
            up = @parent[up]
            out << up.name if up.is_a?(Prism::CallNode) && up.block && descendants(up.block).any? { _1.equal?(r) }
          end
          out
        end
      end.uniq.select { |m| defs_of(m).any? { |d| block_name(d) } }
    end

    # 受け取ったブロックを `name(&b)` と渡す、このファイルのメソッド
    def senders(name)
      @nodes.grep(Prism::CallNode).select { |n| n.name == name && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::LocalVariableReadNode) }
            .filter_map { |n| (d = enclosing(n, Prism::DefNode)) && block_name(d) == n.block.expression.name && defs_of(d.name).any? { _1.equal?(d) } ? d.name : nil }
    end

    def reads(d) = descendants(d).select { |n| n.is_a?(Prism::LocalVariableReadNode) && n.name == block_name(d) }

    def yield_edits(d, names)
      raise GiveUp if rebinds?(d)
      raise GiveUp if d.parameters.location.slice.include?("\n") || @edits[d.parameters]
      # Proc の変数を渡す呼び出しは、yield するだけのメソッドでは受け取れない
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == d.name && n.block.is_a?(Prism::BlockArgumentNode) && !sent?(n.block, names) }

      edits = reads(d).map { |r| yield_edit(r, d, names) }
      ps = d.parameters
      others = ps.compact_child_nodes - [ps.block]
      edits << [ps, -> { others.map { |x| text(x) }.join(", ") }]
    end

    BLOCK_WRITES = [Prism::LocalVariableWriteNode, Prism::LocalVariableTargetNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode, Prism::LocalVariableOperatorWriteNode].freeze

    # メソッド d の中で、`&b` の b に代入するか、同じ名前の別の変数を使うか
    def rebinds?(d)
      b = block_name(d)
      !b.nil? && descendants(d).any? do |n|
        (BLOCK_WRITES.any? { n.is_a?(_1) } && n.name == b) || ((n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode)) && n.locals.include?(b))
      end
    end

    # `&:sym` か、直すメソッドが受け取ったブロックか
    def sent?(b, names)
      return true if b.expression.is_a?(Prism::SymbolNode)

      d = enclosing(b, Prism::DefNode)
      !d.nil? && names.include?(d.name) && defs_of(d.name).any? { _1.equal?(d) } && b.expression.is_a?(Prism::LocalVariableReadNode) && b.expression.name == block_name(d)
    end

    def yield_edit(r, d, names)
      up = @parent[r]
      raise GiveUp unless yieldable?(up.is_a?(Prism::BlockArgumentNode) ? @parent[up] : r, d, names)

      case up
      when Prism::BlockArgumentNode
        call = @parent[up]
        n = defs_of(call.name).empty? ? FORWARDS.fetch(call.name) { raise GiveUp } : yields(d).then { |c| c.size == 1 ? c[0] : raise(GiveUp) }
        raise GiveUp if n > 2 || !call.is_a?(Prism::CallNode)

        block = ["{ yield }", "{ |#{PREFIX}a| yield(#{PREFIX}a) }", "{ |#{PREFIX}a, #{PREFIX}b| yield(#{PREFIX}a, #{PREFIX}b) }"][n]
        head = -> { render(call.location.start_offset, call.message_loc.end_offset, [call.receiver].compact) }
        bare = -> { head.call + ("(#{arguments(call).map { |a| text(a) }.join(", ")})".b unless arguments(call).empty?).to_s }
        return [call, -> { "#{bare.call} #{block}" }] if present?(r, d)

        # ブロックなしで呼ばれたら、相手にもブロックを渡さない
        [call, -> { "(block_given? ? #{bare.call} #{block} : #{bare.call})" }]
      when Prism::CallNode
        return [up, -> { "(!block_given?)" }] if up.name == :nil?
        return [r, -> { "block_given?" }] if up.name == :!

        given = -> { "yield(#{arguments(up).map { |a| text(a) }.join(", ")})" }
        return [up, given] if present?(r, d)
        raise GiveUp unless up.name == :call

        # ブロックなしで呼ばれたら、引数を求めてから、nil の call と同じ例外
        first = arguments(up).all? { |a| read_only?(a) } ? "" : "[#{arguments(up).map { |a| text(a) }.join(", ")}]; "
        [up, -> { "(block_given? ? #{given.call} : (#{first}raise(NoMethodError, \"undefined method 'call' for nil\")))" }]
      else [r, -> { "block_given?" }]
      end
    end

    # n を動かすときには、メソッド d にブロックが渡されていると、文面から言えるか
    def present?(n, d)
      b = block_name(d)
      at = n
      until at.equal?(d)
        up = @parent[at]
        case up
        when Prism::IfNode, Prism::UnlessNode
          side = asks_block(up.predicate, b)
          side = !side if up.is_a?(Prism::UnlessNode) && !side.nil?
          return true if !side.nil? && !up.predicate.equal?(at) && up.statements.equal?(at) == side
        when Prism::StatementsNode
          return true if up.body.take_while { !_1.equal?(at) }.any? { |s| leaves_without_block?(s, b) }
        end
        at = up
      end
      false
    end

    # `return … unless b` のように、ブロックがなければそこで抜ける文か
    def leaves_without_block?(s, b)
      return false unless s.is_a?(Prism::IfNode) || s.is_a?(Prism::UnlessNode)
      return false unless asks_block(s.predicate, b) == s.is_a?(Prism::UnlessNode) && s.statements

      last = s.statements.body.last
      last.is_a?(Prism::ReturnNode) || (last.is_a?(Prism::CallNode) && last.name == :raise && last.receiver.nil?)
    end

    # 条件 e が、ブロックがあることなら true、ないことなら false、ほかなら nil
    def asks_block(e, b)
      case e
      when Prism::ParenthesesNode then e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1 ? asks_block(e.body.body[0], b) : nil
      when Prism::LocalVariableReadNode then e.name == b || nil
      when Prism::CallNode
        return true if e.name == :block_given? && e.receiver.nil?
        return false if e.name == :nil? && e.receiver.is_a?(Prism::LocalVariableReadNode) && e.receiver.name == b

        e.name == :! ? asks_block(e.receiver, b)&.! : nil
      end
    end

    # n からメソッド d まで、Proc になるブロックがないか
    def yieldable?(n, d, names)
      until n.equal?(d)
        up = @parent[n]
        return false if n.is_a?(Prism::LambdaNode) || n.is_a?(Prism::DefNode)
        return false if n.is_a?(Prism::BlockNode) && (!up.is_a?(Prism::CallNode) || up.name == :new || PROCS.include?(up.name) || defs_of(up.name).any? { |x| block_name(x) && !names.include?(x.name) && !@yielding[x.name] })

        n = up
      end
      true
    end

    # private か protected のメソッド。書き換えた後の呼び出しからは呼べない
    def hidden?(d)
      at = container(d)
      return false if at.is_a?(Prism::ProgramNode)

      stmts = @parent[d].is_a?(Prism::StatementsNode) ? @parent[d].body : []
      marks = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && %i[private protected public private_class_method module_function].include?(n.name) }
      return true if marks.any? { |n| arguments(n).any? { |a| a.equal?(d) || ((a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped == d.name.to_s) } && n.name != :public }

      last = stmts.take_while { !_1.equal?(d) }.reverse.find { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[private protected public].include?(s.name) && s.arguments.nil? }
      !last.nil? && last.name != :public
    end

    # --- m が渡す値の数 ---

    # def d が、ブロックに渡す値の数の並び。文面から決まらなければ GiveUp
    def yields(d, seen = [])
      return [] if seen.any? { _1.equal?(d) }

      b = block_name(d)
      raise GiveUp if d.parameters && (d.parameters.keyword_rest.is_a?(Prism::ForwardingParameterNode) || (d.parameters.block && b.nil?))
      raise GiveUp if rebinds?(d)

      descendants(d).drop(1).flat_map do |n|
        case n
        when Prism::YieldNode
          plain_arguments?(n) ? [arguments(n).size] : raise(GiveUp)
        when Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefNode then raise GiveUp
        when Prism::LocalVariableReadNode then n.name == b ? passed(n, d, seen) : []
        else []
        end
      end.uniq
    end

    # メソッド d が、ブロックの値を使うか（自分の値として返すだけなら false）。意味論の Enumerator は、`to_a` などのブロックの値に、
    # CRuby と違うもの（CRuby ではたいてい nil）を返す
    def answers_seen?(d, seen = [])
      return false if seen.any? { _1.equal?(d) }

      seen += [d]
      descendants(d).any? do |n|
        case n
        when Prism::YieldNode then answer_seen?(n, d, seen)
        when Prism::LocalVariableReadNode
          next false unless n.name == block_name(d)

          up = @parent[n]
          if up.is_a?(Prism::BlockArgumentNode) then block_answer_seen?(@parent[up], d, seen)
          else up.is_a?(Prism::CallNode) && %i[call yield === []].include?(up.name) && answer_seen?(up, d, seen)
          end
        else false
        end
      end
    end

    HOLDERS = [*VALUE_HOLDERS, Prism::InNode, Prism::CaseMatchNode].freeze

    # メソッド d の中の式 n の値が、d の値になるほかに使われるか
    def answer_seen?(n, d, seen)
      up = @parent[n]
      case up
      when d.class then !up.equal?(d)
      when Prism::StatementsNode
        return false unless up.body.last.equal?(n)

        holder = @parent[up]
        return block_answer_seen?(@parent[holder], d, seen) if holder.is_a?(Prism::BlockNode)
        return false if holder.equal?(d) || [Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::EnsureNode].any? { holder.is_a?(_1) }

        !HOLDERS.any? { holder.is_a?(_1) } || answer_seen?(holder, d, seen)
      when Prism::ArgumentsNode then !(@parent[up].is_a?(Prism::ReturnNode) && up.arguments.size == 1)
      when Prism::AndNode, Prism::OrNode then up.left.equal?(n) || answer_seen?(up, d, seen)
      when *HOLDERS then (up.respond_to?(:predicate) && up.predicate.equal?(n)) || answer_seen?(up, d, seen)
      else true
      end
    end

    # 呼び出し call が、ブロックの値を使うか
    def block_answer_seen?(call, d, seen)
      return true unless call.is_a?(Prism::CallNode)

      mine = defs_of(call.name)
      return true if mine.any? { |x| answers_seen?(x, seen) }
      return answer_seen?(call, d, seen) if !mine.empty? || %i[map collect flat_map].include?(call.name)

      !IGNORES.include?(call.name)
    end

    # t の Enumerator が、ブロックの値をそのままメソッドに返す呼び出しだけに使われるか
    def answered?(t)
      d = enclosing(t.node, Prism::DefNode)
      up = @parent[t.node]
      sites = [t.node]
      if t.node.receiver.nil? && d
        return false unless up.is_a?(Prism::ArgumentsNode) || up.is_a?(Prism::StatementsNode) || up.is_a?(Prism::DefNode)

        sites = @nodes.grep(Prism::CallNode).select { |n| n.name == d.name && !n.block.is_a?(Prism::BlockNode) && !(n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode)) }
      end
      sites.all? { |n| walked?(n) }
    end

    # `&b` の b を読むところで、渡す値の数
    def passed(n, d, seen)
      up = @parent[n]
      case up
      when Prism::BlockArgumentNode
        call = @parent[up]
        raise GiveUp unless call.is_a?(Prism::CallNode)

        mine = defs_of(call.name)
        counts = mine.flat_map { |x| yields(x, seen + [d]) }
        return counts if !mine.empty? && (call.receiver.nil? || call.receiver.is_a?(Prism::SelfNode))
        raise GiveUp unless FORWARDS.key?(call.name) && call.receiver
        # 中身が Array でなければ、select に2つ渡す Hash か、値の数が違う each を持つものかもしれない
        raise GiveUp unless array?(call.receiver) || !((HASHY.include?(call.name) && hashes?) || paired?)

        counts + [FORWARDS[call.name]]
      when Prism::CallNode
        raise GiveUp unless up.receiver.equal?(n)
        return [] if %i[nil? !].include?(up.name)
        raise GiveUp unless %i[call yield === []].include?(up.name) && plain_arguments?(up)

        [arguments(up).size]
      when Prism::IfNode, Prism::UnlessNode then up.predicate.equal?(n) ? [] : raise(GiveUp)
      when Prism::AndNode, Prism::OrNode then test?(up) ? [] : raise(GiveUp)
      else raise GiveUp
      end
    end

    # 条件の中だけで使う `&&`・`||` か
    def test?(n)
      up = @parent[n]
      up = @parent[up] while [Prism::AndNode, Prism::OrNode, Prism::ParenthesesNode].any? { up.is_a?(_1) } || (up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::ParenthesesNode))
      (up.is_a?(Prism::IfNode) || up.is_a?(Prism::UnlessNode)) && descendants(up.predicate).any? { _1.equal?(n) }
    end

    PAIRS = %i[each_with_index with_index each_with_object with_object].freeze
    # Enumerator を回して、Enumerator でないものを返すメソッド
    PLAIN = %i[to_a entries to_h first count include? member? tally sum min max sort inject reduce class size].freeze

    # 値を2つ以上（か0個）渡す each を持つものか Enumerator が、変数や引数に入るかもしれないファイルか
    def paired?
      return @paired unless @paired.nil?

      wide = @nodes.grep(Prism::DefNode).select { |d| descendants(d).any? { |n| n.is_a?(Prism::YieldNode) ? arguments(n).size != 1 : n.is_a?(Prism::CallNode) && %i[call ===].include?(n.name) && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name == block_name(d) && arguments(n).size != 1 } }.map(&:name)
      @paired = wide.include?(:each) || @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode) && n.block.nil?
        next false unless PAIRS.include?(n.name) || wide.include?(n.name) || (NAMES.include?(n.name) && n.receiver && !wide.empty?)

        !consumed?(n)
      end
    end

    # 値を1つずつ渡すのではない each か、直し方の分からない each があるか
    def paired_each? = defs_of(:each).any? { |d| yields(d) != [1] }

    # Enumerator n を、すぐに回し終えるか
    def consumed?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (up.block.is_a?(Prism::BlockNode) || (up.block.is_a?(Prism::BlockArgumentNode) && up.block.expression.is_a?(Prism::SymbolNode)) || PLAIN.include?(up.name) || (PAIRS.include?(up.name) && consumed?(up)))
    end

    # いつも Array が入る式か
    def array?(e)
      case e
      when Prism::ArrayNode then true
      when Prism::InstanceVariableReadNode
        writes = @nodes.select { |n| n.class.name.match?(/InstanceVariable\w*(?:Write|Target)/) && n.name == e.name }
        !writes.empty? && writes.all? { |w| w.is_a?(Prism::InstanceVariableWriteNode) && w.value.is_a?(Prism::ArrayNode) } && !code.match?(/\battr_(?:writer|accessor)\b|\binstance_variable_set\b/n)
      else false
      end
    end

    # Hash を使うかもしれないファイルか
    def hashes?
      @nodes.any?(Prism::HashNode) || code.match?(/\b(?:Hash|to_h|group_by|tally|each_with_object|partition|invert|Marshal|ENV)\b/n)
    end

    # --- next で回し直してよいか ---

    REPEATS = [Prism::DefNode, Prism::ReturnNode, Prism::YieldNode, Prism::SelfNode, Prism::ConstantReadNode, Prism::InstanceVariableReadNode, Prism::BlockParameterNode, Prism::OptionalParameterNode, Prism::RestParameterNode, Prism::SplatNode,
               Prism::RequiredKeywordParameterNode, Prism::OptionalKeywordParameterNode, Prism::BlockArgumentNode, Prism::ImplicitNode, Prism::KeywordHashNode].freeze

    # メソッド d が、何度呼んでも同じ値を渡し、ほかに何も起こさないか
    def repeats?(d, seen = [])
      return true if seen.any? { _1.equal?(d) }

      descendants(d).all? do |n|
        next true if REPEATS.any? { n.is_a?(_1) } || ALLOWED.any? { n.is_a?(_1) } || returned_copy?(n)
        next false unless n.is_a?(Prism::CallNode)
        next true if (n.receiver.nil? && %i[block_given? __method__ raise].include?(n.name)) || NAMES.include?(n.name)
        next true if n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name == block_name(d) && %i[call nil? === [] yield].include?(n.name)

        mine = defs_of(n.name)
        next false unless mine.all? { |x| repeats?(x, seen + [d]) }

        (PURE.include?(n.name) && (n.receiver || n.name == :loop || core_body?(d))) || !mine.empty? || (reader?(n.name) && n.arguments.nil?)
      end
    end

    # この Enumerator が、`next` などで少しずつ回すものになりえないか。どの `next` の受け手も、次の形で、ほかのメソッドの Enumerator だと
    # 文面から決まるときだけ
    #
    #   def walk; return to_enum(:walk) unless block_given?; …; end
    #   K.new(…).walk.next、または e = k.walk; e.next（k は K.new(…) だけを入れる変数）
    def beside_next?(node)
      at = enclosing(node, Prism::DefNode)
      return false if at.nil?

      @stepped = stepped_methods if @stepped.nil?
      @stepped && !@stepped.include?(at.name)
    end

    # `next` などの受け手になるメソッドの名前。文面から決まらなければ false
    def stepped_methods
      uses = @nodes.of(Prism::CallNode, Prism::SymbolNode).select { |n| names?(n, EXTERNAL) }
      return false unless uses.all? { |n| n.is_a?(Prism::CallNode) && n.name != :zip && n.receiver && !n.safe_navigation? }

      uses.map { |n| written_values(n.receiver)&.map { |v| guarded_walk(v) } }.then { |found| found.all? && found.flatten.all? ? found.flatten.uniq : false }
    end

    # 式 n の値になりうる式。変数なら、このファイルでその名前に入れる値の全部。引数や `a, b = …` の名前なら nil
    def written_values(n)
      return [n] unless n.is_a?(Prism::LocalVariableReadNode)

      named = @nodes.select { |x| x.respond_to?(:name) && x.name == n.name && x.class.name.match?(/LocalVariable|Parameter/) && !x.is_a?(Prism::LocalVariableReadNode) }
      named.map(&:value) if named.any? && named.all?(Prism::LocalVariableWriteNode)
    end

    # ブロックのない `k.walk` で、walk のはじめの文が `return to_enum(…) unless block_given?` なら、walk
    def guarded_walk(n)
      return unless n.is_a?(Prism::CallNode) && n.receiver && n.block.nil? && !n.safe_navigation? && written_values(n.receiver)&.all? { |v| own_object?(v) }

      defs = defs_of(n.name)
      n.name if defs.any? && defs.all? { |d| container(d).is_a?(Prism::ClassNode) && blockless_guard?(d) }
    end

    # このファイルのクラスの `K.new(…)`
    def own_object?(n)
      n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.block.nil? && @nodes.grep(Prism::DefNode).none? { |d| d.name == :new } &&
        (cs = @nodes.grep(Prism::ClassNode).select { |c| c.name == n.receiver.name }).any? && cs.all? { |c| c.superclass.nil? } && !CORE_NAMES.include?(n.receiver.name)
    end

    def blockless_guard?(d)
      first = d.body.is_a?(Prism::StatementsNode) ? d.body.body[0] : nil
      return false unless first.is_a?(Prism::UnlessNode) && first.else_clause.nil? && first.predicate.is_a?(Prism::CallNode) && first.predicate.name == :block_given? && first.statements&.body&.size == 1

      back = first.statements.body[0]
      back.is_a?(Prism::ReturnNode) && arguments(back).size == 1 && (made = arguments(back)[0]).is_a?(Prism::CallNode) && NAMES.include?(made.name) && (made.receiver.nil? || made.receiver.is_a?(Prism::SelfNode))
    end

    # `return self.dup`。写しは呼び出した側に返るだけで、回す値には入らない
    def returned_copy?(n)
      up = @parent[@parent[n]]
      n.is_a?(Prism::CallNode) && %i[dup clone].include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && n.arguments.nil? && n.block.nil? && up.is_a?(Prism::ReturnNode) &&
        @nodes.of(Prism::DefNode, Prism::SymbolNode).none? { |d| %i[dup clone initialize_copy initialize_dup initialize_clone].include?(d.is_a?(Prism::DefNode) ? d.name : d.unescaped.to_sym) }
    end

    # 開いた組み込みのクラスのメソッドか。受け手のない呼び出しは、このファイルに同じ名前の def がなければ、組み込みのメソッド
    def core_body?(d) = container(d).then { |c| c.is_a?(Prism::ClassNode) && CORE_NAMES.include?(c.name) }

    def reader?(name) = @nodes.grep(Prism::CallNode).any? { |n| n.receiver.nil? && n.name == :attr_reader && arguments(n).any? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped == name.to_s } }

    # インスタンス変数を、initialize でしか書き換えないか
    def fixed_ivars?
      @nodes.all? do |n|
        next true unless n.class.name.match?(/InstanceVariable\w*(?:Write|Target)/)

        enclosing(n, Prism::DefNode)&.name == :initialize
      end
    end
  end

  # 開き直した組み込みのクラスの中の `to_enum(:m)`。CorePass が m を関数にする前に、m を呼ぶ `each` を持つクラスにしておく
  class CoreEnumForPass < EnumForPass
    private

    def plan
      super if @nodes.grep(Prism::CallNode).any? { |n| NAMES.include?(n.name) && CORE_NAMES.include?(enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name) }
    end
  end
end
