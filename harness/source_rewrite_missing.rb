# frozen_string_literal: true

require_relative "source_rewrite_method_table"
require_relative "source_rewrite_missing_flow"

module SourceRewrite
  # `respond_to?`・`respond_to_missing?` の答えを文面から読む
  module Answers
    include OneLine

    private

    def line(d)
      (@lines ||= {}.compare_by_identity)[d] ||= begin
        t = one_line(d) || raise(GiveUp)
        node = Prism.parse(t.dup.force_encoding(@enc)).value.statements.body[0]
        ps = node.parameters
        key = ps && (ps.requireds[0] || ps.optionals[0])
        raise GiveUp if key && !key.respond_to?(:name)
        raise GiveUp if key.nil? && ps&.rest.nil? && !ps&.keyword_rest.is_a?(Prism::ForwardingParameterNode)

        inner = descendants(node.body || node)
        raise GiveUp if inner.any? { |n| n.is_a?(Prism::DefNode) && !n.equal?(node) || n.class.name.match?(/::LocalVariable(?!Read)/) && key && n.name == key.name || (n.is_a?(Prism::CallNode) && n.name == :binding) }

        MissingPass::Line.new(t, node, key&.name)
      end
    end

    # `[1] == x` は、x が to_ary に答えると x == [1] を呼ぶ（String は to_str、Hash は to_hash を尋ねる）。defs の名前を変えたり消したりすると
    # 尋ねられなくなるので、比べるメソッドを定義したファイルでは、どの名前にも答えないと文面から決まるものだけを変えてよい
    def handed_equality?(defs)
      return false unless @nodes.any? { |n| n.is_a?(Prism::DefNode) ? COMPARING.include?(n.name) : n.is_a?(Prism::SymbolNode) && COMPARING.include?(n.unescaped.to_sym) }

      defs.any? { |d| %i[to_ary to_str to_hash].any? { |m| !refuses?(d, m) } }
    end

    COMPARING = %i[== <=>].freeze

    def refuses?(d, name)
      MissingPass::Settled.new(line(d), name).falsy?
    rescue GiveUp
      false
    end
  end

  # `method_missing` と `respond_to_missing?` を、呼ばれうる名前ごとの `def` に書き換える（docs/decisions/2026-12-24-method-table.md）。
  #
  #   class G                                  class G
  #     def method_missing(name, *args)          def foo(*args); [:foo, args]; end; def bar(*args); [:bar, args]; end
  #       [name, args]
  #     end                                    end
  #   end
  #   G.new.foo(1); G.new.bar                  G.new.foo(1); G.new.bar
  #
  # `method_missing` の `super` は NoMethodError になる。`x.respond_to?(:foo)` は、`respond_to_missing?` の本体に尋ねる形にする。
  # ファイルに書いていない名前（計算した名前の `send`）には `def` がないので、意味論では対象外になる。
  class MissingPass < Pass
    # 組み込みに渡す値を調べる関数の名前の始まり。書き換えた文面にあれば、`method_missing` を持つ値が組み込みに渡る
    GUARD = "#{PREFIX}missing_"
    include Answers
    include MethodTable
    include OneLine
    include Prelude

    # 足した def が見えるもの
    LISTS = /\b(?:instance_methods|public_instance_methods|private_instance_methods|protected_instance_methods|undefined_instance_methods|methods|public_methods|private_methods|protected_methods|singleton_methods|method_defined\?|public_method_defined\?|private_method_defined\?|protected_method_defined\?|instance_method|public_instance_method|singleton_method|method|public_method|super_method|owner|define_method|define_singleton_method|undef|undef_method|remove_method|prepend|source_location|__method__|caller|caller_locations|backtrace|refine|using|TracePoint|set_trace_func|ObjectSpace|const_missing|remove_const|const_set|instance_eval|instance_exec|class_eval|class_exec|module_exec|eval|binding|BasicObject|Ractor|Marshal|Delegator|SimpleDelegator|DelegateClass|full_message|detailed_message)(?!\w)/n
    # Ruby が値に暗黙に問い合わせる変換の名前
    CONVERSIONS = %i[to_ary to_a to_str to_hash to_proc to_int to_io to_path to_open to_sym to_regexp coerce exception deconstruct deconstruct_keys to_i to_f to_r to_c each call begin end].freeze
    # 足した def に名前を付けられる演算子。値は引数の数
    OPERATORS = { :+ => 1, :- => 1, :* => 1, :/ => 1, :% => 1, :** => 1, :<< => 1, :>> => 1, :& => 1, :| => 1, :^ => 1, :< => 1, :> => 1, :<= => 1, :>= => 1, :[]= => 2, :=~ => 1, :-@ => 0, :+@ => 0, :~ => 0 }.freeze
    OBJECT = (Object.public_instance_methods - %i[pretty_print pretty_print_cycle pretty_print_inspect pretty_print_instance_variables to_json to_yaml]).freeze
    KERNEL = Object.private_instance_methods.freeze

    # method_missing か respond_to_missing? を持つクラス・モジュール
    Owner = Struct.new(:name, :singleton, :missing, :answer) { def hash = object_id; def eql?(other) = equal?(other) }
    # 1行にした def。node は line を読んだもの、key は名前を受け取る引数
    Line = Struct.new(:text, :node, :key)

    private

    def plan
      defs = @nodes.grep(Prism::DefNode)
      own = defs.select { %i[method_missing respond_to_missing?].include?(_1.name) }
      return if own.empty? || code.match?(LISTS) || error_parts_read?
      raise GiveUp if defs.any? { %i[method_added singleton_method_added].include?(_1.name) } || helpers_redefined?
      # 変換のメソッドも定義していれば、この後の段が変換を関数に書き出し、`method_missing` に尋ねるところが文面から消える
      raise GiveUp if defs.any? { %i[to_int to_str to_hash to_ary to_proc coerce].include?(_1.name) }
      # 入れ子の左辺 `a, (b, c) = v` は、中の値に `to_ary` を尋ねる
      raise GiveUp if @nodes.any?(Prism::MultiTargetNode)

      raise GiveUp if spaces.keys.any? { |k| [true, false].any? { |x| member_names(k, x).any? { |m| %i[respond_to? send __send__ public_send extend].include?(m) } } } || %i[Object Kernel BasicObject Module Class].any? { |k| spaces[k] && !(k == :Object && added_first?) }

      @owners = owners(own)
      raise GiveUp if @owners.any? { |o| family(o).any? { |k| CORE_NAMES.include?(k) } || borrowed?(o) }
      @names = names
      raise GiveUp if @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode).any? { |n| n.is_a?(Prism::CallNode) && %i[method_missing respond_to_missing?].include?(n.name) || (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && %w[method_missing respond_to_missing?].include?(n.unescaped) }

      supers
      conversions
      @asked = {}
      questions
      @owners.each { |o| write(o) }
      guard
    rescue GiveUp
      @edits.clear
    end

    # `class Object; def f = …; end` だけの開き直しで、何かが動くより前にあるか。足した f は、どの値も持つので method_missing には来ない
    def added_first?
      ns = spaces[:Object]
      ns.all? { |n| n.is_a?(Prism::ClassNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && !OBJECT.include?(d.name) && !KERNEL.include?(d.name) && !BasicObject.method_defined?(d.name) } } &&
        @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |n| n.constant_path.is_a?(Prism::ConstantPathNode) && n.name == :Object } && defines_only?(ns.max_by { _1.location.start_offset })
    end

    def object_added = @object_added ||= (spaces[:Object] || []).flat_map { |n| (n.body&.body || []).grep(Prism::DefNode).map(&:name) }

    # モジュールの method_missing を、クラスの本体の include・extend のほかで取り込むか、Enumerable が method_missing の each を呼ぶか
    def borrowed?(o)
      return true if family(o).any? { |k| !real(o).include?(:each) && ups(k).include?(:Enumerable) }

      @nodes.grep(Prism::CallNode).any? do |n|
        %i[include extend prepend].include?(n.name) && arguments(n).any? { |a| a.respond_to?(:name) && spaces[a.name] && chain(a.name, false).include?(o.name) } &&
          !(n.receiver.nil? && space?(@parent[@parent[n]]) && !spaces[o.name][0].is_a?(Prism::ClassNode) && false == o.singleton && n.name == :include)
      end
    end

    # 上に同じ名前のメソッドがない `super` も、method_missing に行く
    def supers
      @nodes.of(Prism::SuperNode, Prism::ForwardingSuperNode).each do |n|
        next unless n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)

        d = enclosing(n, Prism::DefNode)
        next if d.nil? || %i[method_missing respond_to_missing? initialize].include?(d.name) || (at = inside(d)).nil?

        @owners.select { _1.missing && (OBJECT + KERNEL + object_added).none?(d.name) }.flat_map { |o| family(o).map { chain(_1, o.singleton) } }.each do |ks|
          raise GiveUp if ks.include?(at) && ks.drop_while { _1 != at }.drop(1).none? { |k| [true, false].any? { |x| member_names(k, x).include?(d.name) } }
        end
      end
    end

    def helpers_redefined? = @nodes.grep(Prism::DefNode).any? { |d| %i[raise is_a? class].include?(d.name) }

    def owners(own)
      found = {}
      own.each do |d|
        c = @parent[@parent[d]]
        # `private def method_missing`
        c = @parent[@parent[c]] if c.is_a?(Prism::CallNode) && c.receiver.nil? && %i[private protected].include?(c.name)
        single = d.receiver.is_a?(Prism::SelfNode)
        if c.is_a?(Prism::SingletonClassNode) && c.expression.is_a?(Prism::SelfNode)
          single = true
          c = @parent[@parent[c]]
        end
        raise GiveUp unless space?(c) && top?(c) && spaces[c.name]&.first.equal?(c) && (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode)) && !CORE_NAMES.include?(c.name)

        o = found[[c.name, single]] ||= Owner.new(c.name, single)
        slot = d.name == :method_missing ? :missing : :answer
        raise GiveUp if o[slot]

        o[slot] = d
      end
      found.values
    end

    # --- 名前 ---

    # 名前 k のクラス・モジュールから上の、このファイルのもの（近い順）。singleton は、クラスの関数を探す順
    def chain(k, singleton, seen = [])
      return [] if spaces[k].nil?
      raise GiveUp if seen.include?(k)

      seen += [k]
      up = spaces[k].filter_map { |c| c.superclass if c.is_a?(Prism::ClassNode) }.first
      above = up.is_a?(Prism::ConstantReadNode) ? chain(up.name, singleton, seen) : []
      mixes = spaces[k].flat_map { |c| body_of(c) }.select { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.name == (singleton ? :extend : :include) }
      mods = mixes.flat_map { |s| arguments(s).reverse }.map { |a| a.is_a?(Prism::ConstantReadNode) ? a.name : a.is_a?(Prism::SelfNode) ? k : raise(GiveUp) } - [k]
      # 後で include したものほど先に見つかる
      [k, *mods.reverse.flat_map { chain(_1, false, seen) }.uniq - above, *above]
    end

    def member_names(k, singleton)
      (@members ||= {})[[k, singleton]] ||= (spaces[k] || []).flat_map { |c| descendants(c) }.flat_map do |s|
        next [] unless inside(s) == k

        single = s.is_a?(Prism::DefNode) && !s.receiver.nil? || enclosing(s, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode)
        next [] unless single == singleton

        case s
        when Prism::DefNode then [s.name]
        when Prism::AliasMethodNode then [s.new_name.unescaped.to_sym]
        when Prism::CallNode
          as = s.receiver.nil? ? arguments(s).select { _1.respond_to?(:unescaped) }.map { _1.unescaped.to_sym } : []
          { attr_reader: as, attr_accessor: as + as.map { :"#{_1}=" }, attr_writer: as.map { :"#{_1}=" }, alias_method: as.first(1), private: [], public: [] }[s.name] || []
        else []
        end
      end
    end

    def inside(s) = enclosing(s, Prism::ClassNode, Prism::ModuleNode)&.name

    # o を継承か include するクラス（o を含む）
    def family(o) = (@family ||= {})[[o.name, o.singleton]] ||= spaces.keys.select { |k| chain(k, o.singleton).include?(o.name) }

    # o の method_missing より前に見つかる、本物のメソッドの名前
    def real(o)
      (@real ||= {})[[o.name, o.singleton]] ||= begin
        tops = family(o).map do |k|
          above = chain(k, o.singleton).drop_while { _1 != o.name }
          names = above.flat_map { member_names(_1, o.singleton) }
          up = spaces[k][0].is_a?(Prism::ClassNode) && [k, *ups(k)].filter_map { spaces[_1]&.map { |c| c.respond_to?(:superclass) ? c.superclass : nil }&.compact&.first }.map(&:name).find { spaces[_1].nil? }
          names += up ? (raise(GiveUp) unless CORE_NAMES.include?(up) && Object.const_defined?(up) && Object.const_get(up).is_a?(Class); o.singleton ? Object.const_get(up).methods : Object.const_get(up).public_instance_methods) : []
          # 開き直した組み込みのクラスとモジュールには、書いた def のほかに元のメソッドもある
          ups(k).each { |m| names += (o.singleton && spaces[m] ? Object.const_get(m).methods : Object.const_get(m).public_instance_methods) if CORE_NAMES.include?(m) && (spaces[m] || Object.const_get(m).instance_of?(Module)) && Object.const_get(m).is_a?(Module) }
          names.uniq - %i[method_missing respond_to_missing?]
        end
        (@loose ||= {})[o] = tops.reduce(:|) - tops.reduce(:&)
        tops.reduce(:|) | OBJECT | object_added | (o.singleton ? (spaces[o.name][0].is_a?(Prism::ClassNode) ? Class : Module).public_instance_methods : [])
      end
    end

    # 値がどこに来うるか。super にしか行かない名前も、method_missing に行くものとして数える
    def flow(owners, asks)
      hidden = Hash.new { |h, m| h[m] = owners.any? { |o| !real(o).include?(m) } }
      MissingFlow.new(@nodes, @parent, family: owners.reject(&:singleton).flat_map { family(_1) }.uniq, singles: owners.select(&:singleton).flat_map { family(_1) }.uniq, stub: hidden, asks:)
    end

    def missing_flow = @missing_flow ||= flow(@owners, true)

    # 受け手 r が method_missing を持つものでありうるか
    def may_miss?(r) = r.nil? || missing_flow.bits(r) & MissingFlow::OWN != 0

    # method_missing を持つものへの、受け手を書いた呼び出しと、method_missing を持つクラスの中の受け手なしの呼び出しの名前
    def names
      seen = []
      tops = @nodes.grep(Prism::DefNode).select { |d| @parent[@parent[d]].equal?(@root) }.map(&:name)
      # method_missing を持つものに、値で決まる名前を送るか尋ねる形。計算した名前は数え上げられない
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send respond_to?].include?(n.name) && !names_of(arguments(n).first(1)) && may_miss?(n.receiver) && !forwarding?(n) }
      # self が method_missing を持つものになりうる、クラスとモジュール
      families = @owners.flat_map { |o| family(o).flat_map { chain(_1, o.singleton) } }.uniq
      @nodes.each do |n|
        case n
        when Prism::CallNode
          m = n.name
          m = names_of(arguments(n).first(1))&.first if %i[send __send__ public_send].include?(m)
          next if m.nil?
          # send は、private なメソッドも呼ぶ
          next (@bare ||= []) << m if %i[send __send__].include?(n.name) && (tops.include?(m) || KERNEL.include?(m))
          # `inject(:+)` は、要素に名前を送る
          if %i[inject reduce].include?(n.name) && n.block.nil? && (last = arguments(n).last) && missing_flow.bits(n) | missing_flow.bits(n.receiver || n) != 0
            seen.concat(names_of([last]) || written_names)
          end
          next (seen << m if may_miss?(n.receiver) || split_parameter?(n.receiver)) unless n.receiver.nil? && n.name == m
          # クラスの本体の self はクラス
          next unless enclosing(n, Prism::DefNode) || @owners.any?(&:singleton)
          next unless @nodes.any? { |k| space?(k) && families.include?(k.name) && k.location.start_offset <= n.location.start_offset && n.location.end_offset <= k.location.end_offset }
          # 受け手なしの呼び出しは、トップレベルの def と Kernel のメソッドに先に行く
          next (@bare ||= []) << m if tops.include?(m) || KERNEL.include?(m)

          (@vcalls ||= []) << m if n.variable_call?
          seen << m
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then may_miss?(n.receiver) && seen.push(n.read_name, n.write_name)
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then may_miss?(n.receiver) && seen.push(:[], :[]=)
          seen << n.binary_operator if n.respond_to?(:binary_operator)
        when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::ClassVariableOperatorWriteNode, Prism::ConstantOperatorWriteNode then missing_flow.own_target?(n) && seen << n.binary_operator
        when Prism::CallTargetNode then may_miss?(n.receiver) && seen << n.name
        when Prism::BlockArgumentNode
          call = @parent[n]
          seen << n.expression.unescaped.to_sym if n.expression.is_a?(Prism::SymbolNode) && [call.respond_to?(:receiver) ? call.receiver : nil, *(call.arguments&.arguments || [])].compact.any? { missing_flow.bits(_1) != 0 }
        end
      end
      # 意味論の対象外の印は、前の段が足したもので、method_missing に届く呼び出しではない
      seen = seen.uniq - [:"#{PREFIX}out_of_model"]
      hidden = hidden_names
      raise GiveUp if hidden.any? { |m| seen.include?(m) && explicit?(m) }

      @tops = tops
      seen
    end

    # 文面にある Symbol と文字列のうち、メソッドの名前になるもの。計算した名前は数え上げられない
    def written_names
      raise GiveUp if code.match?(/\b(?:to_sym|intern)\b/n) || @nodes.of(Prism::InterpolatedSymbolNode, Prism::InterpolatedStringNode).any?

      names_of(@nodes.of(Prism::SymbolNode, Prism::StringNode)).to_a.select { |m| m.match?(/\A[a-z_]\w*[?!]?\z/) || OPERATORS.key?(m) }
    end

    # 配列を分けて受け取るブロックの引数で、method_missing を持つものが中にあるもの（`[[o, 1]].map { |a, b| a - b }`）
    def split_parameter?(r)
      return false unless r.is_a?(Prism::LocalVariableReadNode) && missing_flow.bits(r) != 0

      bindings(r)&.any? { |b| b.is_a?(Prism::RequiredParameterNode) && (@parent[b].is_a?(Prism::MultiTargetNode) || @parent[b].is_a?(Prism::ParametersNode) && @parent[@parent[b]].is_a?(Prism::BlockParametersNode) && @parent[b].compact_child_nodes.size > 1) }
    end

    # method_missing の中の `@o.send(name, …)` の name は、呼ばれた名前に決まる
    def forwarding?(n)
      a = arguments(n)[0]
      d = enclosing(n, Prism::DefNode)
      d && a.is_a?(Prism::LocalVariableReadNode) && @owners.any? { |o| o.missing.equal?(d) || o.answer.equal?(d) } && (d.parameters&.requireds&.first || d.parameters&.optionals&.first).then { |p| p.respond_to?(:name) && p.name == a.name }
    end

    def explicit?(m) = @nodes.grep(Prism::CallNode).any? { |n| (n.name == m || (n.name == :public_send && names_of(arguments(n).first(1)) == [m])) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) }

    # private・protected にしたメソッドの名前
    def hidden_names
      return [] unless code.match?(/\b(?:private|protected|private_class_method)\b/n)

      @nodes.grep(Prism::CallNode).select { |n| %i[private protected private_class_method].include?(n.name) && n.receiver.nil? }.flat_map do |n|
        as = arguments(n)
        next as.flat_map { |a| a.is_a?(Prism::DefNode) ? [a.name] : a.respond_to?(:unescaped) ? [a.unescaped.to_sym] : descendants(a).select { _1.respond_to?(:unescaped) }.map { |x| x.unescaped.to_sym } } if as.any?

        after = @parent[n].body.drop_while { !_1.equal?(n) }.drop(1).take_while { |s| !(s.is_a?(Prism::CallNode) && s.name == :public && s.arguments.nil?) }
        after.flat_map { |s| s.is_a?(Prism::DefNode) ? [s.name] : s.is_a?(Prism::CallNode) ? arguments(s).select { _1.respond_to?(:unescaped) }.map { _1.unescaped.to_sym } : [] }
      end
    end

    # o に足す def の名前
    def stubs(o)
      return [] if o.missing.nil?

      (@stubs ||= {})[[o.name, o.singleton]] ||= begin
        out = @names - real(o)
        raise GiveUp if out.any? { |m| @loose[o].include?(m) || (@bare || []).include?(m) && explicit?(m) }

        # Enumerable の each_slice・each_cons は、受け手が size を持つときだけ呼ぶ。足す def は「持つ」ことになってしまう
        raise GiveUp if !o.singleton && out.include?(:size) && code.match?(/\bEnumerable\b/n) && code.match?(/\beach_(?:slice|cons)\b/n)
        raise GiveUp if (@names & real(o)).any? { |m| defined_late?(o, m) }

        out.select { |m| m.match?(/\A[a-z_A-Z]\w*[?!=]?\z/) || OPERATORS.key?(m) || m == :[] }
      end
    end

    # クラスを開き直して足すメソッドを、足す前にも呼ぶか（足す前は method_missing に行く）
    def defined_late?(o, m)
      family(o).flat_map { chain(_1, o.singleton) }.uniq.any? do |k|
        spaces[k].drop(1).any? do |c|
          gives?(c, m) && spaces[k].take_while { !_1.equal?(c) }.none? { gives?(_1, m) } &&
            @nodes.grep(Prism::CallNode).any? { |n| n.location.start_offset < c.location.start_offset && (n.is_a?(Prism::CallNode) && (n.name == m || %i[respond_to? send __send__ public_send].include?(n.name))) }
        end
      end
    end

    # クラスの本体 c が、m を定義するか、m を持つモジュールを include するか
    def gives?(c, m)
      body = descendants(c)
      return true if body.any? { |s| inside(s) == c.name && defines?(s, m) }

      body.select { |s| s.is_a?(Prism::CallNode) && %i[include extend].include?(s.name) }.flat_map { arguments(_1) }.any? { |a| a.is_a?(Prism::ConstantReadNode) && spaces[a.name] && chain(a.name, false).any? { |k| member_names(k, false).include?(m) } }
    end

    # s が、メソッド m を定義する文か
    def defines?(s, m)
      return s.name == m if s.is_a?(Prism::DefNode)
      return s.new_name.unescaped == m.to_s if s.is_a?(Prism::AliasMethodNode)

      s.is_a?(Prism::CallNode) && %i[attr_reader attr_writer attr_accessor alias_method].include?(s.name) && arguments(s).any? { |a| a.respond_to?(:unescaped) && [a.unescaped, "#{a.unescaped}="].include?(m.to_s) }
    end

    def parent_owner(o, slot)
      ks = family(o).map { |k| chain(k, o.singleton).drop_while { _1 != o.name }.drop(1).find { |u| @owners.any? { |x| x.name == u && x.singleton == o.singleton && x[slot] } } }.uniq
      raise GiveUp if ks.size > 1

      ks[0] && @owners.find { |x| x.name == ks[0] && x.singleton == o.singleton }
    end

    # --- 暗黙の変換 ---

    # `puts x`・`*x`・`a, b = x` などは、method_missing に to_ary・to_a を尋ねる。super に行くと決まっていれば、ないのと同じ
    def conversions
      open = @owners.select { |o| o.missing && CONVERSIONS.any? { |m| !quiet_conversion?(o, m) } }
      asks = @owners.any? { |o| o.answer && Settled.new(line(o.answer), :to_str).falsy? != true }
      raise GiveUp if handed_equality?(@owners.filter_map(&:answer))

      # respond_to_missing? だけを持つクラスは、尋ねられても false か、名前のない変換を呼ぶだけ
      return if open.empty? && !asks

      open = @owners if open.empty?
      f = flow(open, asks)
      @guards = f.converted.to_h { |n| [n, @parent[n].is_a?(Prism::CallNode) ? "within" : "plain"] }.compare_by_identity
      f.splitting_blocks.each { |b| @guards[splitter(b, f)] = "split" }
    end

    # ブロック b に要素を渡す受け手。受け手が、要素を1つずつ渡す組み込みのメソッドか、それを中の値に渡すだけの method_missing のとき
    def splitter(b, f)
      c = @parent[b]
      raise GiveUp unless c.is_a?(Prism::CallNode) && c.receiver && !method_names.include?(c.name) && !%i[send __send__ public_send call instance_exec instance_eval define_method new tap then].include?(c.name)
      raise GiveUp if arguments(c).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) || f.own?(a) }
      # 要素は、引数より前に、1度だけ調べる
      raise GiveUp if [b, *arguments(c)].any? { |a| changes?(a) || (descendants(a).any? { |x| x.is_a?(Prism::CallNode) && method_names.include?(x.name) } && @nodes.grep(Prism::DefNode).any? { |d| changes?(d) }) }

      c.receiver
    end

    # 配列や Hash の中身を変えうるものが、n の中にあるか
    def changes?(n)
      descendants(n).any? do |x|
        x.class.name.match?(/::(?:Index|Call)\w*(?:Write|Target)Node\z/) ||
          (x.is_a?(Prism::CallNode) && %i[[]= << push append unshift prepend insert concat replace fill store map! collect! merge! update sort! sort_by! reverse! rotate! shuffle! flatten! default=].include?(x.name) &&
            !(x.name == :<< && x.receiver.is_a?(Prism::IntegerNode)))
      end
    end

    # `def method_missing(m, *a, &b) = @o.send(m, *a, &b)` の `@o` の名前。ほかの形なら nil
    def held(o)
      return nil if o.missing.nil? || o.singleton

      l = line(o.missing)
      n = l.node.body
      n = n.body[0] if n.is_a?(Prism::StatementsNode) && n.body.size == 1
      return nil unless n.is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(n.name) && n.receiver.is_a?(Prism::InstanceVariableReadNode) && !n.safe_navigation?

      as, ps = arguments(n), l.node.parameters
      plain = as.size == 2 && as[0].is_a?(Prism::LocalVariableReadNode) && as[0].name == l.key && as[1].is_a?(Prism::SplatNode) && as[1].expression.is_a?(Prism::LocalVariableReadNode) && as[1].expression.name == (ps.rest.name if ps.rest.respond_to?(:name))
      only = ps.requireds.size == 1 && [ps.optionals, ps.posts, ps.keywords].all?(&:empty?) && ps.keyword_rest.nil?
      # 自分のブロックを足す転送は、値に渡すだけの形ではない
      passed = n.block.nil? || n.block.is_a?(Prism::BlockArgumentNode) && (n.block.expression.nil? || n.block.expression.is_a?(Prism::LocalVariableReadNode) && n.block.expression.name == ps.block&.name)
      n.receiver.name if plain && only && passed
    end

    HELD = "#{PREFIX}missing_held"

    # 変換を問い合わせられるところに来うる式を、method_missing を持つものが来たら対象外で止まる関数で包む。受け手は、要素だけを調べる
    # （method_missing を持つものが受け手なら、変換でなく、その名前で method_missing を呼ぶ）
    def guard
      return if @guards.nil? || @guards.empty?

      @guards.each do |n, f|
        up = @parent[n]
        place = up.is_a?(Prism::CallNode) || up.is_a?(Prism::SplatNode) || up.is_a?(Prism::MultiWriteNode) && n.equal?(up.value) || up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode)
        raise GiveUp if !place || [Prism::SelfNode, Prism::SplatNode, Prism::KeywordHashNode, Prism::BlockArgumentNode, Prism::BlockNode, Prism::ForwardingArgumentsNode].any? { n.is_a?(_1) } || heredocs_in?(n)
        raise GiveUp if (d = enclosing(n, Prism::DefNode)) && @owners.any? { |o| o.missing.equal?(d) || o.answer.equal?(d) }

        was = @edits[n]
        @edits[n] = -> { "#{PREFIX}missing_#{f}(#{was ? instance_exec(&was) : inner(n)})" }
      end
      prepend_definitions { guards }
    end

    # 定義より前に動きうるので、クラスは名前で調べる
    def guards
      objects = @owners.reject(&:singleton).flat_map { family(_1) }.uniq
      classes = @owners.select(&:singleton).flat_map { family(_1) }.uniq
      # 中の値にそのまま渡すもの
      holders = objects.select { |k| chain(k, false).filter_map { |u| @owners.find { |o| o.name == u && !o.singleton && o.missing } }.first.then { |o| o && held(o) } }
      # 組み込みのクラスやモジュールを受け継がないクラスのオブジェクトは、要素を持たない
      mine = spaces.keys.select { |k| spaces[k][0].is_a?(Prism::ClassNode) && ([k, *ups(k)].all? { |u| spaces[u] && spaces[u].all? { |c| c.is_a?(Prism::ModuleNode) || c.superclass.nil? || c.superclass.is_a?(Prism::ConstantReadNode) && spaces[c.superclass.name] } }) }
      # 中身を調べる each などが自作なら、元の操作にない呼び出しが増える
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| %i[each begin end].include?(d.name) && !mine.include?(owner_class(d)&.name) }
      # クラスを名前で調べるので、自作の `def self.to_s` があると、元の操作にない呼び出しが増える
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| %i[to_s name inspect].include?(d.name) && (d.receiver || singleton_def?(d)) }

      list = ->(ks) { "[#{ks.map { _1.to_s.inspect }.join(", ")}]" }
      stop = "#{PREFIX}out_of_model(\"a conversion of an object that answers any name\")"
      own = ["#{list.(objects)}.include?(x.class.to_s)", *("[\"Class\", \"Module\"].include?(x.class.to_s) && #{list.(classes)}.include?(\"\#{x}\")" if classes.any?)].join(" || ")
      plain = [*%w[Integer Float String Symbol NilClass TrueClass FalseClass Proc].map { "x.is_a?(#{_1})" }, "[\"Class\", \"Module\"].include?(x.class.to_s)"].join(" || ")
      # 同じ配列を何度も中に持つ値は、深さが小さくても回数が増えるので、調べた配列と Hash の数 c にも上限を置く
      "def #{PREFIX}missing_plain(x, n = 0, c = [0]) = (#{own}) ? #{stop} : #{PREFIX}missing_within(x, n, c); " \
        "def #{PREFIX}missing_within(x, n = 0, c = [0]); if n > 100 || ((x.is_a?(Array) || x.is_a?(Hash)) && (c[0] += 1) > 5_000); #{PREFIX}out_of_model(\"a value nested this deep\"); elsif x.is_a?(Array); x.each { |e| #{PREFIX}missing_plain(e, n + 1, c) }; elsif x.is_a?(Hash); x.each { |k, v| #{PREFIX}missing_plain(k, n + 1, c); #{PREFIX}missing_plain(v, n + 1, c) }; " \
        "elsif x.is_a?(Range); #{PREFIX}missing_plain(x.begin); #{PREFIX}missing_plain(x.end); " \
        "elsif !(#{plain} || #{list.(mine)}.include?(x.class.to_s)); #{PREFIX}out_of_model(\"a value that may hold an object that answers any name\"); end; x; end; " + (@guards.value?("split") ? "def #{PREFIX}missing_split(x); if #{own}; #{list.(holders)}.include?(x.class.to_s) ? #{PREFIX}missing_split(x.#{HELD}) : #{stop}; else; #{PREFIX}missing_within(x); end; x; end; " : "")
    end

    def quiet_conversion?(o, m)
      return true if denied?(o, m)

      Settled.new(line(o.missing), m).up? && ((up = parent_owner(o, :missing)).nil? || quiet_conversion?(up, m))
    end

    # respond_to_missing? が、名前 m に false を返すと決まっているか
    def denied?(o, m)
      up = parent_owner(o, :answer)
      return !up.nil? && denied?(up, m) if o.answer.nil?

      s = Settled.new(line(o.answer), m)
      s.falsy? && (!s.up? || up.nil? || denied?(up, m))
    end

    # 名前を1つに決めたときに、本体がどうなるかを文面から決める。決まらなければ nil
    class Settled
      UP = Object.new.freeze
      def initialize(line, name)
        @key = line.key
        @name = name
        @result = catch(:unknown) { run(line.node.body) }
      end

      def up? = @result.equal?(UP)

      # false・nil か、（上に respond_to_missing? がないときの）super
      def falsy? = up? || @result == [false] || @result == [nil]

      private

      # 値は [v]、super は UP、決まらなければ throw
      def run(n)
        case n
        when nil, Prism::NilNode then [nil]
        when Prism::StatementsNode
          n.body[0..-2].each do |s|
            return run(s.arguments&.arguments&.first) if s.is_a?(Prism::ReturnNode)

            if (s.is_a?(Prism::IfNode) || s.is_a?(Prism::UnlessNode)) && (s.is_a?(Prism::IfNode) ? s.subsequent : s.else_clause).nil?
              taken = truth(s.predicate) ^ s.is_a?(Prism::UnlessNode)
              next unless taken

              return run(s.statements.body[0].arguments&.arguments&.first) if s.statements&.body&.first.is_a?(Prism::ReturnNode)
            end
            throw :unknown
          end
          run(n.body.last)
        when Prism::ParenthesesNode then run(n.body)
        when Prism::ReturnNode then run(n.arguments&.arguments&.first)
        when Prism::SuperNode, Prism::ForwardingSuperNode then UP
        when Prism::TrueNode then [true]
        when Prism::FalseNode then [false]
        when Prism::SymbolNode then [n.unescaped.to_sym]
        when Prism::StringNode then [n.unescaped]
        when Prism::RegularExpressionNode then n.closing == "/" ? [Regexp.new(n.unescaped)] : throw(:unknown)
        when Prism::LocalVariableReadNode then n.name == @key ? [@name] : throw(:unknown)
        when Prism::ArrayNode then [n.elements.map { plain(_1) }]
        when Prism::IfNode then truth(n.predicate) ? run(n.statements) : run(n.subsequent)
        when Prism::UnlessNode then truth(n.predicate) ? run(n.else_clause) : run(n.statements)
        when Prism::ElseNode then run(n.statements)
        when Prism::CaseNode
          v = plain(n.predicate || throw(:unknown))
          w = n.conditions.find { |c| c.conditions.any? { |x| plain(x) === v } }
          run(w ? w.statements : n.else_clause)
        when Prism::AndNode then truth(n.left) ? run(n.right) : [false]
        when Prism::OrNode then (v = run(n.left)).equal?(UP) ? throw(:unknown) : v[0] ? v : run(n.right)
        when Prism::CallNode then [call(n)]
        else throw :unknown
        end
      end

      def plain(n) = (v = run(n)).equal?(UP) ? throw(:unknown) : v[0]
      def truth(n) = plain(n) ? true : false

      def call(n)
        throw :unknown if n.block || n.safe_navigation? || n.receiver.nil?
        r = plain(n.receiver)
        as = (n.arguments&.arguments || []).map { plain(_1) }
        ok = case r
             when Symbol then %i[== != to_s name to_sym start_with? end_with? =~ match? id2name length size].include?(n.name)
             when String then %i[== != to_s to_sym start_with? end_with? include? =~ match? length size].include?(n.name)
             when Array then %i[include? member?].include?(n.name)
             when Regexp then %i[match? =~ ===].include?(n.name)
             when true, false, nil then %i[! nil?].include?(n.name)
             when Integer then %i[== != > < >= <=].include?(n.name)
             end
        throw :unknown unless ok
        r.public_send(n.name, *as)
      rescue StandardError
        throw :unknown
      end
    end

    # --- respond_to? ---

    def questions
      asks = @nodes.grep(Prism::CallNode).select { |n| n.name == :respond_to? }
      by_name = asks.group_by { |n| names_of(arguments(n).first(1))&.first }
      by_name.each do |m, ns|
        # 名前が値で決まるもの。respond_to_missing? の中のものは、名前を決めてから読む
        next if m.nil?

        ns.each { |n| question(n, m) unless enclosing(n, Prism::DefNode).then { |d| d && @owners.any? { |o| o.missing.equal?(d) || o.answer.equal?(d) } } }
      end
    end

    def question(n, m)
      return unless may_miss?(n.receiver)
      raise GiveUp if @owners.any? { defined_late?(_1, m) }
      raise GiveUp if n.safe_navigation? || arguments(n).size > 2

      concerned = @owners.reject { |o| real(o).include?(m) && !@loose[o].include?(m) }
      concerned = concerned.select { |o| o.answer || stubs(o).include?(m) || parent_owner(o, :answer) }
      concerned = concerned.select { |o| family(o).include?(n.receiver.receiver.name) } if n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :new && n.receiver.receiver.is_a?(Prism::ConstantReadNode)
      # まだ定義していないクラスの値はない
      later, concerned = concerned.partition { |o| spaces[o.name][0].location.end_offset > n.location.start_offset && inside(n) != o.name }
      raise GiveUp if later.any? && enclosing(n, Prism::DefNode)

      # 上のクラスと同じ def に尋ねるもの
      concerned = concerned.reject { |o| concerned.any? { |x| !x.equal?(o) && x.answer && x.singleton == o.singleton && family(x).include?(o.name) } }
      return if concerned.empty?

      raise GiveUp if concerned.any? { |o| (family(o).flat_map { chain(_1, o.singleton) } - chain(o.name, o.singleton)).any? { |k| [true, false].any? { |x| member_names(k, x).include?(m) } } }

      # 子孫のクラスから順に尋ねる
      concerned = concerned.sort_by { |o| family(o).size }
      t = temp
      tests = concerned.map do |o|
        who = o.singleton ? "#{t}.equal?(#{o.name})" : "#{t}.is_a?(#{o.name})"
        raise GiveUp if o.singleton && family(o).size > 1

        a = o.answer ? o : parent_owner(o, :answer)
        @asked[a] = (@asked[a] || []) | [m] if a
        "#{who} ? #{a ? "(#{t}.#{answer_name(m)} ? true : false)" : "false"} : "
      end
      rest = arguments(n).size == 1 ? "" : ", #{text(arguments(n)[1])}"
      @edits[n] = -> { "((#{t} = #{n.receiver ? text(n.receiver) : "self"}); #{tests.join}#{t}.respond_to?(:#{m}#{rest}))" }
    end

    def answer_name(m) = "#{PREFIX}answers_#{m.to_s.sub(/[?!=]\z/) { |x| { "?" => "_p", "!" => "_b", "=" => "_w" }[x] }}"

    # --- 足す def ---

    def write(o)
      ms = stubs(o)
      if o.missing
        kept = "def #{HELD} = #{held(o)}" if @guards&.value?("split") && held(o)
        place(o.missing, [*kept, *ms.map { |m| stub(o, m) }].map(&:b).join("; ".b))
      end
      return unless o.answer

      # 上のクラスの respond_to_missing? に尋ねるもの
      asked = @owners.select { |x| x.singleton == o.singleton && x.answer && (x.equal?(o) || family(o).include?(x.name) || family(x).include?(o.name)) }.flat_map { @asked[_1] || [] }.uniq
      answers = asked.map { |m| answer(o, m).b }.join("; ".b)
      place(o.answer, answers)
    end

    # 書き換える def の d のところに、足す def を置く。`private` の後ろの d は、足す def まで private にしないように、本体の先頭に置く
    def place(d, defs)
      up = @parent[d]
      mark = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      raise GiveUp if mark && arguments(mark).size > 1
      return @edits[d] = -> { defs + blank(d) } if mark.nil? && !hidden_after?(d)

      @edits[mark || d] = -> { blank(mark || d) }
      return if defs.empty?

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      head = c.is_a?(Prism::SingletonClassNode) ? c.expression : c.is_a?(Prism::ClassNode) && c.superclass || c.constant_path
      (@heads ||= Hash.new { |h, k| h[k] = [] }.compare_by_identity)[head] << defs
      @edits[head] = -> { "#{inner(head)}; ".b + @heads[head].join("; ".b) }
    end

    # d の前に、名前を書かない `private`・`protected` があって、`public` で戻していないか
    def hidden_after?(d)
      last = @parent[d].body.take_while { !_1.equal?(d) }.reverse.find { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.arguments.nil? && %i[private protected public module_function].include?(s.name) }
      last && last.name != :public
    end

    # メソッド m のときの本体。名前の引数は `:m` に、`super` は up が返す文面にする
    def body(l, m, up)
      b = l.node.body
      return "nil" if b.nil?

      from = b.location.start_offset
      out = l.text.byteslice(from, b.location.length)
      nodes = descendants(b)
      parents = {}.compare_by_identity
      nodes.each { |n| n.compact_child_nodes.each { |c| parents[c] = n } }
      direct = nodes.select { |n| direct?(n, l.key, m) }
      dropped = direct.map { arguments(_1)[0] }
      edits = direct.flat_map do |n|
        first, second = [*arguments(n), n.block].map { _1.location.start_offset }
        [[n.message_loc.start_offset, n.message_loc.length, m.to_s], [first, second - first, ""]]
      end
      edits += nodes.reject { |n| dropped.any? { _1.equal?(n) } }.filter_map do |n|
        at = [n.location.start_offset, n.location.length]
        if n.is_a?(Prism::LocalVariableReadNode) && n.name == l.key
          up_node = parents[n]
          up_node = parents[up_node] while up_node && !(up_node.is_a?(Prism::SuperNode))
          next if up_node
          raise GiveUp if parents[n].is_a?(Prism::ImplicitNode)

          [*at, ":#{symbol(m)}"]
        elsif n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) then [*at, up.(n)]
        end
      end
      edits.sort_by { |start, *| -start }.each { |start, size, t| out[start - from, size] = t.b }
      out
    end

    # `@o.send(name, …, &b)` を `@o.m(…, &b)` と書けるか。意味論の send は、中身のわからない `&b` を受け取らない。
    # private なメソッドは send だけが呼べる
    def direct?(n, key, m)
      return false unless n.is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(n.name) && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression
      return false if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || !m.match?(/\A[a-z_]\w*[?!]?\z/)

      a = arguments(n)[0]
      a.is_a?(Prism::LocalVariableReadNode) && a.name == key && !(KERNEL + Module.private_instance_methods + @tops + hidden_names).include?(m)
    end

    def symbol(m) = m.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) || OPERATORS.key?(m) || m == :[] ? m.to_s : raise(GiveUp)

    def stub(o, m)
      # 足す def の引数の数は1通り
      raise GiveUp if OPERATORS.key?(m) && @nodes.grep(Prism::CallNode).any? { |n| n.name == m && n.receiver && (arguments(n).size != OPERATORS[m] || arguments(n).any?(Prism::SplatNode)) }

      l = line(o.missing)
      parent = parent_owner(o, :missing)
      parent = nil if parent && !stubs(parent).include?(m) && raise(GiveUp)
      up = lambda do |n|
        next forwarded(l, n) if parent
        raise GiveUp if (@vcalls || []).include?(m) || @tops.include?(m) || KERNEL.include?(m)

        raise GiveUp if o.singleton && busy_class_name?
        who = o.singleton ? "#{spaces[o.name][0].is_a?(Prism::ClassNode) ? "class" : "module"} \#{#{shown("self.name")}}" : "an instance of \#{#{shown("self.class")}}"
        "raise(NoMethodError, \"undefined method '#{m}' for #{who}\")"
      end
      if held(o) && (OPERATORS.key?(m) || m == :[]) && m != :[]=
        # 演算子は、名前を Symbol で渡さずに書く。ブロックは渡さないので、つけて呼ぶところがあれば読まない
        raise GiveUp if o.missing.parameters.block && @nodes.grep(Prism::CallNode).any? { |n| n.block && (n.name == m || (a = arguments(n)[0]).is_a?(Prism::SymbolNode) && a.unescaped.to_sym == m) }

        raise GiveUp if m == :[] && @nodes.grep(Prism::CallNode).any? { |n| n.name == m && arguments(n).any?(Prism::SplatNode) }

        vs = Array.new(OPERATORS[m] || index_size) { "#{PREFIX}a#{_1}" }
        text = m == :[] ? "#{held(o)}[#{vs.join(", ")}]" : vs.empty? ? "#{m.to_s.delete("@")}#{held(o)}" : "#{held(o)} #{m} #{vs[0]}"
        return "def #{m}#{"(#{vs.join(", ")})" if vs.any?}; #{text}; end"
      end
      settled = Settled.new(l, m)
      head, pre = head(l, m)
      # super にしか行かないとわかる名前
      return "def #{"self." if o.missing.receiver}#{m}(*); #{up.(l.node)}; end" if settled.up? && parent.nil? && head.match?(/\A\((?:.*, )?\*/)
      "def #{"self." if o.missing.receiver}#{m}#{head}; #{pre}#{body(l, m, up)}; end"
    end

    # 上のクラスの method_missing に行く super は、上のクラスの同じ名前の def に行く
    def forwarded(l, n)
      return "super" if n.is_a?(Prism::ForwardingSuperNode) && n.block.nil?
      raise GiveUp unless n.is_a?(Prism::SuperNode)

      as = n.arguments&.arguments || []
      raise GiveUp unless as[0].is_a?(Prism::LocalVariableReadNode) && as[0].name == l.key

      rest = as.drop(1).map(&:slice)
      rest << n.block.slice if n.block.is_a?(Prism::BlockArgumentNode)
      raise GiveUp if n.block.is_a?(Prism::BlockNode)

      "super(#{rest.join(", ")})"
    end

    # 名前の後ろの引数の並びと、本体の前に置く文
    def head(l, m)
      ps = l.node.parameters
      forward = ps.keyword_rest.is_a?(Prism::ForwardingParameterNode)
      rest = ps.rest&.respond_to?(:name) ? ps.rest.name : nil
      if m.end_with?("=") && m.match?(/\w=\z/) || OPERATORS.key?(m) || m == :[]
        return fixed(ps, rest, m, forward)
      end
      raise GiveUp unless ps.rest || forward || arity_ok?(ps, m)

      if l.key
        list = ps.compact_child_nodes.drop(1).map(&:slice).join(", ")
        return ["(#{list})", ""]
      end
      return ["(#{ps.slice})", ""] if rest.nil?

      ["(#{ps.slice})", "#{rest} = [:#{symbol(m)}, *#{rest}]; "]
    end

    def fixed(ps, rest, m, forward)
      raise GiveUp if forward

      size = OPERATORS[m] || (m == :[] ? index_size : 1)
      others = (ps.requireds + ps.optionals).drop(ps.requireds.empty? && ps.optionals.empty? ? 0 : 1)
      vs = Array.new(size) { |i| others[i] ? others[i].name.to_s : "#{PREFIX}a#{i}" }
      raise GiveUp if others.size > size || ps.requireds.size + ps.optionals.size - 1 < size && ps.rest.nil?

      pre = +""
      pre << "#{rest} = [#{[*(ps.requireds.empty? && ps.optionals.empty? ? [":#{symbol(m)}"] : []), *vs.drop(others.size)].join(", ")}]; " if rest
      pre << "#{ps.block.name} = nil; " if ps.block&.name
      if ps.keywords.any? || ps.keyword_rest
        raise GiveUp if ps.keywords.any? || @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.name == m && arguments(n).any?(Prism::KeywordHashNode) }

        pre << "#{ps.keyword_rest.name} = {}; " if ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode) && ps.keyword_rest.name
      end
      [size.zero? ? "" : "(#{vs.join(", ")})", pre]
    end

    # `x[…]` の引数の数
    def index_size
      sizes = @nodes.grep(Prism::CallNode).select { |n| n.name == :[] && n.receiver }.map { arguments(_1).size }.uniq
      sizes.size == 1 ? sizes[0] : raise(GiveUp)
    end

    # 引数の数が合わないときの ArgumentError は、数が1つずれる
    def arity_ok?(ps, m)
      low = ps.requireds.size - 1
      high = low + ps.optionals.size
      @nodes.all? { |n| !n.is_a?(Prism::CallNode) || n.name != m || (arguments(n).none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) } && arguments(n).size.between?(low, high)) }
    end

    def answer(o, m)
      l = line(o.answer)
      ps = l.node.parameters
      parent = parent_owner(o, :answer)
      raise GiveUp if l.key.nil? && !(ps.rest && ps.rest.name.nil?)

      flag = ps && (ps.requireds + ps.optionals)[1]
      pre = flag && descendants(l.node.body || l.node).any? { |n| n.is_a?(Prism::LocalVariableReadNode) && n.name == flag.name } ? "#{flag.name} = false; " : ""
      up = ->(_n) { parent ? "super()" : "false" }
      "def #{"self." if o.answer.receiver}#{answer_name(m)}; #{pre}#{body(l, m, up)}; end"
    end
  end
end
