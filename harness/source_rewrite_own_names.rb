# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # ふつうのクラスとモジュールが定義した、`p`・`raise`・`send`・`new`・`class` など、どのオブジェクトにもある組み込みのメソッドと
  # 同じ名前のメソッドを、別の名前にする（docs/decisions/2026-12-25-own-names.md）。Ruby はこれらの名前を自分からは呼ばないので、
  # 文面にある呼び出しだけを直せばよい。
  #
  #   class C                                    class C
  #     def p(x) = "own #{x}"                      def __sr_own_p(x) = "own #{x}"
  #     def go = p(1)                              def go = __sr_own_p(1)
  #   end                                        end
  #   o.p(2)                                     ((t = o).respond_to?(:__sr_own_p) ? t.__sr_own_p(2) : t.p(2))
  class OwnNamePass < Pass
    include MethodTable

    NAMES = { p: "p", puts: "puts", print: "print", raise: "raise", new: "new", class: "class", send: "send", __send__: "send2", public_send: "psend",
              instance_variable_get: "ivar_get", instance_variable_set: "ivar_set", object_id: "object_id", __id__: "id2", equal?: "equal", to_sym: "to_sym", method: "method" }.transform_values { "#{PREFIX}own_#{_1}" }.freeze
    # 名前を引数に取るもの
    BY_NAME = %i[send __send__ public_send method respond_to? instance_method public_method define_method].freeze
    SENDS = %i[send __send__ public_send].freeze
    # 名前や self の中身が見えるもの
    SEEN = /\b(?:methods|public_methods|singleton_methods|singleton_class|singleton_method|define_singleton_method|method_defined\?|public_method_defined\?|instance_methods|public_instance_methods|undef|undef_method|remove_method|method_missing|respond_to_missing\?|caller|caller_locations|backtrace|full_message|refine|using|TracePoint|ObjectSpace|eval|class_eval|module_eval|class_exec|binding|const_missing|BasicObject|def (?:self\.)?respond_to\?)(?!\w)/n

    private

    def plan
      # クラスの本体の中の定義（インスタンスメソッドと、クラスの関数）
      @own = Hash.new { |h, k| h[k] = [] }
      @single = Hash.new { |h, k| h[k] = [] }
      @core = []
      @nodes.each { |n| defined(n) }
      return if @own.empty? && @single.empty?

      @names = (@own.keys + @single.keys).uniq
      raise GiveUp if (@core - [:new]).intersect?(@names) || code.match?(SEEN) || hooks? || extended?
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| @names.include?(n.name) && @parent[@parent[n]].is_a?(Prism::ProgramNode) }

      # 文字列かシンボルで、ほかの所に書いてある名前
      @loose = []
      @nodes.each { |n| symbol(n) }
      check_names
      @nodes.each { |n| rewrite(n) }
    rescue GiveUp
      @edits.clear
    end

    # n が NAMES のメソッドを作るなら、作るクラスを覚える
    def defined(n)
      case n
      when Prism::DefNode
        return unless NAMES.key?(n.name)

        up = @parent[@parent[n]]
        return if up.is_a?(Prism::ProgramNode)

        single = up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode) ? !(up = @parent[@parent[up]]).nil? : n.receiver.is_a?(Prism::SelfNode)
        # `def self.new` は OwnNewPass が読む
        return if single && n.name == :new

        raise GiveUp if n.receiver && !n.receiver.is_a?(Prism::SelfNode)
        note(single ? @single : @own, n.name, up)
      when Prism::CallNode
        return unless n.receiver.nil? && %i[attr_reader attr_accessor attr alias_method].include?(n.name)

        made = n.name == :alias_method ? arguments(n).first(1) : arguments(n)
        names = made.grep(Prism::SymbolNode).map { _1.unescaped.to_sym } & NAMES.keys
        names.each { |m| note(@own, m, @parent[@parent[n]]) }
      when Prism::AliasMethodNode
        m = n.new_name.slice.delete_prefix(":").to_sym
        note(@own, m, @parent[@parent[n]]) if NAMES.key?(m)
      end
    end

    # `$stdout` に入れたオブジェクトの puts・print は、Ruby が呼ぶ（StreamPass が読む）
    def note(table, name, up)
      return if %i[puts print].include?(name) && code.match?(/\$std|\$>|\bSTD(?:OUT|ERR)\b|\bStringIO\b|\bIO\b/n)

      # 開いた組み込みのクラスのものは、CorePass が読む
      return @core |= [name] if up.respond_to?(:name) && CORE_NAMES.include?(up.name)
      raise GiveUp unless space?(up) && spaces[up.name]&.any? { _1.equal?(up) }

      table[name] |= [up.name]
    end

    # 付け替えた名前のシンボルと文字列。どこで使うかがわかるものだけ
    def symbol(n)
      return unless n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)

      s = n.unescaped.b
      return unless @names.any? { |m| s == m.to_s }

      up = @parent[n]
      return if up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::AssocNode)
      # `&:p`・`o.send(:p)`・`attr_reader :p` は rewrite で直す
      return if up.is_a?(Prism::BlockArgumentNode) && n.is_a?(Prism::SymbolNode)

      call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : nil
      first = call.is_a?(Prism::CallNode) && arguments(call)[0].equal?(n)
      return if first && SENDS.include?(call.name) && !@names.include?(call.name)
      return if call.is_a?(Prism::CallNode) && call.receiver.nil? && %i[attr_reader attr_accessor alias_method attr].include?(call.name)
      # Struct のメンバーは、呼ぶ所で受け手を見分ける
      return if call.is_a?(Prism::CallNode) && %i[Struct Data].include?((call.receiver.name if call.receiver.is_a?(Prism::ConstantReadNode)))

      # ほかの所にあれば、名前が実行時に決まる呼び出しに渡るかもしれない
      raise GiveUp if first && BY_NAME.include?(call.name)

      @loose |= [s.to_sym]
    end

    # 名前が実行時に決まる呼び出しに渡るかもしれない名前は、send の1つだけなら、send のところで見分ける
    def check_names
      return if @loose.empty?

      open = @nodes.grep(Prism::CallNode).select { |c| BY_NAME.include?(c.name) && !@names.include?(c.name) && !names_of(arguments(c).first(1)) }
      raise GiveUp if open.any? && @loose.size > 1 || open.any? { |c| !SENDS.include?(c.name) || arguments(c).empty? || arguments(c)[0].is_a?(Prism::SplatNode) }
    end

    def rewrite(n)
      case n
      when Prism::DefNode then definition(n) if @names.include?(n.name) && !@parent[@parent[n]].is_a?(Prism::ProgramNode) && !(n.name == :new && singleton_def?(n))
      when Prism::AliasMethodNode then [n.new_name, n.old_name].each { |x| rename_symbol(x, @parent[@parent[n]]) }
      when Prism::BlockArgumentNode
        return unless n.expression.is_a?(Prism::SymbolNode) && @own.key?(m = n.expression.unescaped.to_sym)

        x = temp
        @edits[n] = -> { raise GiveUp }
        call = @parent[n]
        raise GiveUp unless call.is_a?(Prism::CallNode) && call.block.equal?(n)

        # `f(&:p)` を `f { |x| … }` に
        @edits.delete(n)
        @edits[call] = -> { block_call(call, x, m) }
      when Prism::CallNode then call(n)
      when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then compound(n) if @own.key?(n.read_name)
      end
    end

    def definition(d)
      at = d.name_loc
      zsuper(d)
      raise GiveUp if descendants(d).any? { |c| c.is_a?(Prism::CallNode) && c.name == :__method__ }

      @edits[d] = -> { render(d.location.start_offset, at.start_offset, [d.receiver].compact) + NAMES[d.name] + render(at.end_offset, d.location.end_offset, [d.parameters, d.body].compact) }
    end

    # 上のクラスが定義していないときの super は、組み込みのメソッド
    def zsuper(d)
      up = @parent[@parent[d]]
      supers = descendants(d).select { |s| (s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode)) && enclosing(s, Prism::DefNode).equal?(d) }
      return if supers.empty?
      raise GiveUp unless [Prism::ClassNode, Prism::ModuleNode].any? { up.is_a?(_1) } && d.receiver.nil?
      return if up.is_a?(Prism::ClassNode) && ups(up.name).any? { @own[d.name].include?(_1) }
      # モジュールの super の次は、include したクラスで決まる。どのクラスでも、モジュールより上にほかの定義がないこと
      raise GiveUp if up.is_a?(Prism::ModuleNode) && [up.name, *below(up.name)].any? { |k| ups(k).any? { |u| (u != up.name && @own[d.name].include?(u) && !ups(u).include?(up.name)) || (spaces[u].nil? && !%i[Object Comparable Enumerable Kernel].include?(u)) } }
      raise GiveUp if ups(up.name).any? { |u| spaces[u].nil? && !%i[Object Comparable Enumerable Kernel].include?(u) } || d.name == :new

      supers.each do |s|
        args = s.is_a?(Prism::SuperNode) ? arguments(s) : (d.parameters.nil? ? [] : nil)
        p = d.parameters
        raise GiveUp if args.nil? && (p.optionals + p.posts + p.keywords + [p.rest, p.keyword_rest, p.block].compact).any? || args.nil? && !p.requireds.all?(Prism::RequiredParameterNode)
        raise GiveUp if s.block && !s.block.is_a?(Prism::BlockArgumentNode)

        args ||= p.requireds.map { _1.name.to_s }
        @edits[s] = -> { "#{"self." unless PRIVATE.include?(d.name)}#{d.name}(".b + [*args, s.block].compact.map { text(_1).b }.join(", ".b) + ")" }
      end
    end

    def rename_symbol(x, up)
      m = x.slice.delete_prefix(":").to_sym
      return unless @own.key?(m)

      # 別名の元の名前は、そのクラスのものか、組み込みのもの
      raise GiveUp unless space?(up)
      return unless own?(m, up.name)

      @edits[x] = -> { (x.slice.start_with?(":") ? ":" : "") + NAMES[m] }
    end

    def call(n)
      if n.receiver.nil? && %i[attr_reader attr_accessor attr].include?(n.name) && arguments(n).any? { |a| a.is_a?(Prism::SymbolNode) && @own.key?(a.unescaped.to_sym) }
        return accessor(n)
      end
      if n.receiver.nil? && n.name == :alias_method
        return arguments(n).grep(Prism::SymbolNode).each { |x| rename_symbol(x, @parent[@parent[n]]) }
      end
      if SENDS.include?(n.name) && !@names.include?(n.name) && (m = names_of(arguments(n).first(1))&.first) && @names.include?(m)
        raise GiveUp if n.name == :public_send && n.receiver.nil?

        return choose(n, m) { |own| [n.name, [own ? ":#{NAMES[m]}" : text(arguments(n)[0]), *arguments(n).drop(1).map { text(_1) }]] }
      end
      return named(n) if SENDS.include?(n.name) && !@names.include?(n.name) && @loose.any? && !names_of(arguments(n).first(1))
      return unless @names.include?(n.name)

      where = place(n, n.name)
      return if where == :other
      return rename(n) if where == :own

      choose(n, n.name) { |own| [own ? NAMES[n.name] : n.name, arguments(n).map { text(_1) }] }
    end

    # 名前が実行時に決まる `o.send(k)`
    def named(n)
      raise GiveUp if n.name == :public_send && n.receiver.nil?

      m = @loose[0]
      k = temp
      name = arguments(n)[0]
      choose(n, m, also: -> { "(#{k} = ".b + text(name).b + ").to_s == \"#{m}\" && ".b }) { |own| [n.name, [own ? ":#{NAMES[m]}" : k, *arguments(n).drop(1).map { text(_1) }]] }
    end

    # クラス k（か、その上）が m を定義するか
    def own?(m, k) = [k, *ups(k)].any? { @own[m].include?(_1) }

    def below(k) = spaces.keys.select { |c| c != k && ups(c).include?(k) }

    # 呼び出しの受け手が m を定義したクラスのものか: :own・:other・:unknown
    def place(n, m)
      r = n.receiver
      # クラスの値の new は、組み込みのものか、OwnNewPass が読むもの
      return :other if m == :new && r.is_a?(Prism::ConstantReadNode) && class_constant?(r)
      return :other if r.is_a?(Prism::ConstantReadNode) && r.name == :Kernel && spaces[:Kernel].nil?
      return :other if [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { r.is_a?(_1) }
      if r.is_a?(Prism::ConstantReadNode) && (spaces[r.name] || CORE_NAMES.include?(r.name) && @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == r.name })
        return :other if @single[m].empty?
        return @single[m].include?(r.name) ? :own : :unknown
      end
      if r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && spaces[r.receiver.name] && @nodes.grep(Prism::DefNode).none? { |d| d.name == :new && singleton_def?(d) }
        return own?(m, r.receiver.name) ? :own : :other
      end
      return :unknown unless r.nil? || r.is_a?(Prism::SelfNode)

      # ブロックの中の self は、instance_eval・define_method などで替わる
      raise GiveUp if in_block?(n) && code.match?(/\b(?:instance_eval|instance_exec|define_method)\b/n)

      d = enclosing(n, Prism::DefNode)
      k = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      if k.nil?
        return :other if d.nil?

        # トップレベルの def を、m を定義したクラスの中から（ほかの関数を通してでも）呼ぶと、self はそのクラスのもの
        raise GiveUp if called_from?(d.name) { |c| enclosing(c, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode) }

        return :other
      end
      raise GiveUp unless space?(k) && spaces[k.name]
      # 前の段が足した呼び出し
      raise GiveUp if d && d.slice.include?(PREFIX)
      raise GiveUp if enclosing(n, Prism::BlockNode) && descendants(k).any? { |c| c.is_a?(Prism::CallNode) && %i[new define].include?(c.name) && c.receiver.is_a?(Prism::ConstantReadNode) && %i[Class Struct Data Module].include?(c.receiver.name) && c.block }

      if d.nil? || singleton_def?(d)
        return :other if @single[m].empty?
        return @single[m].include?(k.name) ? :own : :unknown
      end
      return :own if own?(m, k.name)
      # Object のメソッドの self はどのクラスのものでもよく、モジュールのメソッドの self は、extend したクラスの値かもしれない
      return :unknown if CORE_NAMES.include?(k.name) || k.is_a?(Prism::ModuleNode) && @single[m].any?

      below(k.name).any? { own?(m, _1) } ? :unknown : :other
    end

    # n がブロックか lambda の中にあるか
    def in_block?(n) = !enclosing(n, Prism::BlockNode, Prism::LambdaNode).nil?

    def class_constant?(r)
      return true if spaces[r.name]

      writes = @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name == r.name }
      writes.empty? ? CORE_NAMES.include?(r.name) : writes.size == 1 && record?(writes[0].value)
    end

    # m を定義したモジュールを extend すると、オブジェクトやクラスの値のメソッドが後から替わる
    def extended?
      @nodes.grep(Prism::CallNode).any? do |n|
        n.name == :extend &&
          arguments(n).any? { |a| !a.is_a?(Prism::ConstantReadNode) || !spaces[a.name] || @names.any? { |m| own?(m, a.name) } }
      end
    end

    def rename(n)
      at = n.message_loc
      raise GiveUp if at.nil?

      @edits[n] = -> { render(n.location.start_offset, at.start_offset, [n.receiver].compact) + NAMES[n.name] + (n.variable_call? ? "()" : "") + render(at.end_offset, n.location.end_offset, [n.arguments, n.block].compact) }
    end

    # 受け手がどのクラスのものかわからない呼び出し。private にしたものは respond_to? では見えない
    def choose(n, m, also: nil)
      raise GiveUp if n.safe_navigation? || (n.arguments || n.block) && descendants(n).any? { |x| x.is_a?(Prism::DefNode) || heredoc?(x) }
      raise GiveUp if (@own[m] + @single[m]).any? { |k| spaces[k].any? { |c| descendants(c).any? { |x| x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[private protected].include?(x.name) } } }

      t = temp
      # `self.p(1)` は、受け手を書かない呼び出しと同じく、private のメソッドも呼べる
      mine = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      @edits[n] = lambda do
        r = n.receiver ? text(n.receiver).b : "self".b
        parts = [true, false].map do |own|
          name, as = yield(own)
          block = n.block.is_a?(Prism::BlockArgumentNode) ? text(n.block) : nil
          as = [*as, block].compact.map { |a| one(a, own) }.join(", ".b)
          next other(t, m).b if !own && also.nil? && name.to_sym == m && (mine ? IDS : OTHER).include?(m)

          bare = mine && !own && PRIVATE.include?(name.to_sym)
          "#{"#{t}." unless bare}#{name}".b + (as.empty? ? "".b : "(".b + as + ")") + (n.block.is_a?(Prism::BlockNode) ? " ".b + one(text(n.block), own) : "")
        end
        (also ? "(#{t} = ".b + r + "; ".b + also.call + "(".b + asks(n, m, t, t.b) : "((".b + asks(n, m, t, r)) + ") ? ".b + parts[0] + " : ".b + parts[1] + ")"
      end
    end

    # m を定義していない受け手 t では、呼び出しが例外になるものと、値が起動ごとに変わるもの
    IDS = %i[object_id __id__].freeze
    OTHER = [:p, :raise, *IDS].freeze
    PRIVATE = %i[p puts print raise].freeze

    def other(t, m)
      return "(%w[Class Module].index(#{t}.class.to_s) ? #{PREFIX}out_of_model(\"a call of #{m} on a class\") : raise(NoMethodError, \"private method '#{m}' called for \#{#{kind_text(t)}}\"))" unless IDS.include?(m)

      "(#{t}.is_a?(Integer) && #{t}.abs < 4611686018427387904 ? 2 * #{t} + 1 : #{t}.nil? ? 8 : true == #{t} ? 20 : false == #{t} ? 0 : #{PREFIX}out_of_model(\"object_id\"))"
    end

    # 例外の message の、受け手の書き方
    def kind_text(v)
      "(#{v}.nil? ? \"nil\" : true == #{v} ? \"true\" : false == #{v} ? \"false\" : \"an instance of \#{#{v}.class}\")"
    end

    # t に入れた受け手 r が、m を定義したクラスのものか。クラスの定義が全部すむまで何も動かないファイルでは、クラスで調べる
    # （組み込みのクラスの値の respond_to? は、意味論の対象外）
    def asks(n, m, t, r)
      ks = @own[m]
      last = ks.map { spaces[_1][-1] }.max_by { _1.location.start_offset }
      shown = @single[m].empty? && @nodes.grep(Prism::DefNode).none? { |d| d.name == :is_a? }
      if shown && (defines_only?(last) || n.location.start_offset > last.location.end_offset)
        return ks.each_with_index.map { |k, i| (i.zero? ? "(#{t} = ".b + r + ")" : t.b) + ".is_a?(#{k})" }.join(" || ".b)
      end

      # 組み込みのクラスの値の respond_to? は、意味論の対象外
      return "%w[Class Module].index((#{t} = ".b + r + ").class.to_s).nil? && #{t}.respond_to?(:#{NAMES[m]})" if @single[m].empty? && !@names.include?(:class)

      "(#{t} = ".b + r + ").respond_to?(:#{NAMES[m]})"
    end

    # 引数とブロックは2回書くので、1回目は1行にする
    def one(text, own) = own && text.b.include?("\n") ? one_line(text).b : text.b

    def block_call(n, x, m)
      own = "((#{asks(n, m, t = temp, x.b)}) ? #{t}.#{NAMES[m]} : #{OTHER.include?(m) ? other(t, m) : "#{t}.#{m}"})".b
      stop = n.arguments ? n.arguments.location.end_offset : n.message_loc.end_offset
      head = render(n.location.start_offset, stop, [n.receiver, n.arguments].compact)
      open = @src.byteslice(n.message_loc.end_offset, 1) == "("
      head + (open && n.arguments ? ")" : "") + " { |#{x}| ".b + own + " }"
    end

    # `attr_accessor :a, :p` を `attr_accessor :a; def p=(v); @p = v; end; def __sr_own_p = @p` に
    def accessor(n)
      raise GiveUp unless arguments(n).all?(Prism::SymbolNode) && @parent[n].is_a?(Prism::StatementsNode)

      mine, rest = arguments(n).partition { @own.key?(_1.unescaped.to_sym) }
      out = rest.empty? ? [] : ["#{n.name} #{rest.map(&:slice).join(", ")}"]
      out += mine.map { |a| "def #{a.unescaped}=(v); @#{a.unescaped} = v; end" } if n.name == :attr_accessor
      out += mine.map { |a| "def #{NAMES[a.unescaped.to_sym]} = @#{a.unescaped}" }
      @edits[n] = -> { "#{out.join("; ")}#{blank(n)}" }
    end

    # `o.p += v` を `(t = o; t.p = t.p + v)` に
    def compound(n)
      raise GiveUp if n.safe_navigation? || n.receiver.nil?

      t = temp
      m = n.read_name
      read = "((#{asks(n, m, u = temp, t.b)}) ? #{u}.#{NAMES[m]} : #{OTHER.include?(m) ? other(u, m) : "#{u}.#{m}"})"
      @edits[n] = lambda do
        v = text(n.value).b
        set = "#{t}.#{m} = ".b
        body = case n
               when Prism::CallOperatorWriteNode then set + "#{read} #{n.binary_operator} (".b + v + ")"
               when Prism::CallOrWriteNode then "#{read} || (".b + set + v + ")"
               else "#{read} && (".b + set + v + ")"
               end
        "(#{t} = ".b + text(n.receiver).b + "; ".b + body + ")"
      end
    end
  end
end
