# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # クラス自身が `name`・`to_s`・`inspect` を定義したファイルの、クラスの値の見せ方（docs/decisions/2026-12-27-reflection-calls.md）。
  #
  #   class C; def self.name = "c"; end     class C; def self.__sr_own_name = "c"; end
  #   C.name                                C.__sr_own_name
  #   k.name                                __sr_class_name(k)     k が C か C の子なら自分の定義、ほかは k.name
  #   puts k・"#{k}"・p k・[k].inspect       中で to_s・inspect を呼ぶ分も、関数の呼び出しに書き出す
  #
  # 定義が後から変わりうるファイルと、書き出せない形で to_s・inspect を呼びうるファイルは、書き換えない。
  class ClassTextPass < Pass
    include Prelude

    TEXTS = %i[name to_s inspect].freeze
    # 名前の値や、組み込みの中から呼びうるもの
    BY_NAME = %i[send __send__ public_send method public_method singleton_method define_method define_singleton_method alias_method undef_method remove_method instance_method
                 attr attr_reader attr_accessor attr_writer inject reduce to_enum enum_for].freeze
    HIDDEN = /\b(?:instance_eval|instance_exec|class_eval|module_eval|class_exec|module_exec|eval|binding|module_function|refine|method_missing|const_missing|BasicObject|singleton_class|define_singleton_method)\b/n
    # to_s・inspect を中で呼ぶもののうち、書き出さないもの
    SHOWING = /\b(?:format|sprintf|printf|warn|abort|display|putc|pp|Set|to_set|Struct|Data|Enumerator|lazy|to_enum|enum_for|each_entry|StringIO|STDOUT|STDERR|ENV|Rational|Complex)\b|\$(?:stdout|stderr|>|!(?!\.class\b))|\.\s*cause\b|%[pswiWI]/n
    # 組み込みの操作が投げるときの文面に、クラスの name・to_s・inspect が入らない例外
    PLAIN_ERRORS = %i[ZeroDivisionError StopIteration FiberError LocalJumpError SystemStackError NotImplementedError].freeze
    # 組み込みの操作が投げるときの文面に、クラスの name は入りうるが、inspect は入らない例外（KeyError・FrozenError には入る）
    NAMED_ERRORS = %i[ArgumentError NameError NoMethodError].freeze
    # 渡すブロックが `to_s` などを呼ぶもの
    BLOCK_TEXTS = %i[gsub gsub! sub sub!].freeze

    private

    def plan
      @defs = Hash.new { |h, k| h[k] = {} }
      @nodes.grep(Prism::DefNode).each { |d| own_def(d) }
      return if @defs.empty?
      raise GiveUp if helpers_redefined? || code.match?(HIDDEN)

      raise GiveUp if undone?(TEXTS) || renewed_constants? || hidden_texts?
      @owned = @defs.values.flat_map(&:keys).uniq
      raise GiveUp if shown? && own_collections?
      check_order
      check_names
      raise GiveUp if shown? && code.match?(SHOWING)

      @defs.each_value { |ds| ds.each_value { |d| rename(d) } }
      @nodes.each { |n| use(n) }
      prepend_definitions { helpers } if @spelled
    rescue GiveUp
      @edits.clear
    end

    def shown? = @owned.include?(:to_s) || @owned.include?(:inspect)

    # `private_class_method :name` と、`class << self` の中の `private`。改名した関数は公開される
    def hidden_texts?
      @nodes.of(Prism::CallNode).any? do |n|
        as = n.arguments&.arguments || []
        as = as.drop(1) if %i[send __send__ public_send].include?(n.name) && as[0].is_a?(Prism::SymbolNode) && (sent = as[0].unescaped.b.to_sym)
        case sent || n.name
        when :private_class_method then as.any? { |a| !literal_name?(a) || TEXTS.include?(a.unescaped.b.to_sym) }
        when :private, :protected then !enclosing(n, Prism::SingletonClassNode).nil?
        end
      end
    end

    # 自分の to_s・inspect を持つ Array・Hash があるか。足す関数は、Array と Hash の中身を自分で書き出す
    def own_collections?
      core = %i[Array Hash]
      made = @nodes.of(Prism::ClassNode).select { |c| core.include?(c.name) || c.superclass.respond_to?(:name) && core.include?(c.superclass.name) }
      grown = made.map(&:name)
      loop do
        more = @nodes.of(Prism::ClassNode).select { |c| !made.include?(c) && (grown.include?(c.name) || c.superclass.respond_to?(:name) && grown.include?(c.superclass.name)) }
        break if more.empty?

        made += more
        grown |= more.map(&:name)
      end
      made.any? && @nodes.of(Prism::DefNode).any? { |d| %i[to_s inspect].include?(d.name) && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).then { |k| made.include?(k) || k.is_a?(Prism::ModuleNode) } } ||
        @nodes.of(Prism::CallNode).any? { |n| n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Class && n.block && n.arguments&.arguments&.first.then { |a| a.respond_to?(:name) && [*core, *grown].include?(a.name) } }
    end

    # クラス・モジュールの本体の `def self.name`
    def own_def(d)
      return unless TEXTS.include?(d.name)

      k = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      inside = enclosing(d, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode)
      if d.receiver.nil? && !inside
        # ほかのクラスの値に届く定義
        raise GiveUp if k.nil? || %i[Class Module Object Kernel].include?(k.name) || (k.is_a?(Prism::ModuleNode) && code.match?(/\bextend\b/n))

        return
      end
      body = inside ? enclosing(d, Prism::SingletonClassNode) : k
      raise GiveUp unless (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode)) && k&.constant_path.is_a?(Prism::ConstantReadNode) && @parent[d].equal?(body.body) && d.parameters.nil? && !@defs[k.name].key?(d.name)
      raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } || heredocs_in?(d)

      @defs[k.name][d.name] = d
    end

    # 定義は、そのクラスをはじめて開いた本体にあって、その前に動くコードがないこと
    def check_order
      @spaces = @nodes.of(Prism::ClassNode, Prism::ModuleNode).group_by(&:name)
      @defs.each do |k, ds|
        first = @spaces[k].min_by { _1.location.start_offset }
        raise GiveUp unless @parent[@parent[first]].is_a?(Prism::ProgramNode) && ds.values.all? { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(first) }

        last = ds.values.map { _1.location.start_offset }.max
        raise GiveUp if first.body.body.any? { |s| s.location.end_offset <= last && !still?(s) }
      end
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::CallNode) && %i[dup clone].include?(n.name) }
    end

    # 本体の文のうち、クラスの値を見せないもの
    def still?(s)
      case s
      when Prism::DefNode, Prism::AliasMethodNode, Prism::SingletonClassNode then true
      when Prism::ConstantWriteNode, Prism::InstanceVariableWriteNode, Prism::ClassVariableWriteNode then descendants(s.value).none? { |x| x.is_a?(Prism::CallNode) || x.is_a?(Prism::SelfNode) || x.is_a?(Prism::EmbeddedStatementsNode) }
      when Prism::CallNode then s.receiver.nil? && %i[include private public protected attr_reader attr_writer attr_accessor].include?(s.name)
      else false
      end
    end

    # shown? のファイルで、関数に書き出す組み込みの呼び出し
    WRITERS = %i[join puts print p].freeze

    def check_names
      own = @nodes.grep(Prism::DefNode).map(&:name)
      raise GiveUp if own.intersect?(%i[class is_a?]) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :== && (singleton_def?(d) || enclosing(d, Prism::SingletonClassNode)) }
      # to_str・to_ary は、join と puts が呼ぶ
      raise GiveUp if shown? && (own + @nodes.grep(Prism::SymbolNode).map { |s| s.unescaped.b.to_sym }).intersect?([*WRITERS, :to_str, :to_ary])
      # `k.name += "x"`
      raise GiveUp if @nodes.any? { |n| [Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode].any? { |k| n.is_a?(k) } && @owned.include?(n.read_name) }

      named = @nodes.of(Prism::SymbolNode, Prism::StringNode).select { |s| (shown? ? TEXTS + WRITERS : TEXTS).include?(s.unescaped.b.to_sym) }
      raise GiveUp if named.any? { |s| by_name?(s) || s.is_a?(Prism::SymbolNode) && @parent[s].is_a?(Prism::CallNode) && @parent[s].receiver.equal?(s) }
      # `m = :to_s; xs.map(&m)`
      raise GiveUp if @nodes.grep(Prism::BlockArgumentNode).any? { |b| !b.expression.nil? && !b.expression.is_a?(Prism::SymbolNode) } && named.any? { |s| s.is_a?(Prism::SymbolNode) && loose_name?(s) }
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| BY_NAME.first(6).include?(n.name) && !n.arguments.nil? && !literal_name?(n.arguments.arguments[0]) }
      # `alias label name`
      raise GiveUp if @nodes.grep(Prism::AliasMethodNode).any? { |a| [a.new_name, a.old_name].any? { |s| !s.is_a?(Prism::SymbolNode) || TEXTS.include?(s.unescaped.b.to_sym) } }
      # 組み込みの操作が投げる例外の文面は、受け手のクラスの name・to_s や、値の inspect を呼ぶ
      raise GiveUp if code.match?(/\$!(?!\.class\b)|\.\s*cause\b/n)
      raise GiveUp if @nodes.grep(Prism::RescueNode).any? do |r|
        names = r.exceptions.map { |e| e.is_a?(Prism::ConstantReadNode) ? e.name : :Exception }
        r.reference && (names.empty? || names.any? { |k| !own_error?(k) && !plain_error?(k) }) && !(r.reference.is_a?(Prism::LocalVariableTargetNode) && only_class?(r))
      end
    end

    # 組み込みの操作が投げる例外 k の文面に、このファイルが定義した見せ方が入らないか。`throw` の UncaughtThrowError は ArgumentError で、
    # Symbol でないキーワードの ArgumentError には、キーの inspect が入る
    def plain_error?(k)
      return true if PLAIN_ERRORS.include?(k)

      NAMED_ERRORS.include?(k) && @owned == [:inspect] && !code.match?(/\bthrow\b/n) &&
        (k != :ArgumentError || !@nodes.any?(Prism::AssocSplatNode) || @nodes.grep(Prism::AssocNode).all? { |a| a.key.is_a?(Prism::SymbolNode) })
    end

    # このファイルの例外クラスか。組み込みの操作は投げない
    def own_error?(k) = @nodes.of(Prism::ClassNode, Prism::ConstantWriteNode).any? { |c| c.name == k } && !CORE_NAMES.include?(k)

    # rescue で受け取った e を、`e.class` にだけ使うか
    def only_class?(r)
      reads = @nodes.grep(Prism::LocalVariableReadNode).select { |v| v.name == r.reference.name }
      reads.all? { |v| (c = @parent[v]).is_a?(Prism::CallNode) && c.name == :class && c.receiver.equal?(v) }
    end

    def by_name?(s)
      c = @parent[@parent[s]]
      return !block_symbol?(s) if @parent[s].is_a?(Prism::BlockArgumentNode)

      c.is_a?(Prism::CallNode) && BY_NAME.include?(c.name) && !(%i[attr attr_reader attr_accessor].include?(c.name) && c.receiver.nil? && enclosing(c, Prism::SingletonClassNode, Prism::ClassNode).is_a?(Prism::ClassNode))
    end

    # 名前を値として持ち回る Symbol か。Hash のキーと attr_reader などの引数は除く
    def loose_name?(s)
      up = @parent[s]
      return false if up.is_a?(Prism::BlockArgumentNode) || (up.is_a?(Prism::AssocNode) && up.key.equal?(s))

      !(up.is_a?(Prism::ArgumentsNode) && %i[attr attr_reader attr_writer attr_accessor].include?(@parent[up].respond_to?(:name) ? @parent[up].name : nil))
    end

    def literal_name?(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)

    # `xs.map(&:name)` の `:name` か
    def block_symbol?(s) = (c = @parent[@parent[s]]).is_a?(Prism::CallNode) && c.receiver && !c.safe_navigation? && YieldPass::ONE.include?(c.name) && !method_names.include?(c.name)

    def rename(d)
      # 改名すると、本体の `__method__` の答えが変わる
      raise GiveUp if !d.body.is_a?(Prism::StatementsNode) || descendants(d).any? { |x| x.is_a?(Prism::CallNode) && %i[__method__ __callee__].include?(x.name) }

      head = "def #{"self." if d.receiver}#{own(d.name)}"
      @edits[d] = -> { d.equal_loc ? padded(d, "#{head} = (#{text(d.body)}", ")") : padded(d, "#{head}; #{text(d.body)}", "; end") }
    end

    # 元と同じ数の改行を、front と back の間に入れる。式でないものは、with_lines が括弧で包めない
    def padded(n, front, back)
      lines = @src.byteslice(n.location.start_offset, n.location.length).count("\n") - front.b.count("\n")
      front.b + "\n" * [lines, 0].max + back.b
    end

    def own(name) = "#{PREFIX}own_#{name}"

    # --- 使うところ ---

    def use(n)
      case n
      when Prism::CallNode then call(n)
      when Prism::BlockArgumentNode
        return unless n.expression.is_a?(Prism::SymbolNode) && TEXTS.include?(m = n.expression.unescaped.to_sym) && (m == :name ? @owned.include?(m) : shown?)

        c = @parent[n]
        x = temp
        @items = true
        # 値を2つ渡す Hash や Enumerator なら、対象外で止める
        spell(c) { "#{helper(:items)}((#{text(c.receiver)})).#{c.name}#{"(#{c.arguments.arguments.map { text(_1) }.join(", ")})" if c.arguments} { |#{x}| #{helper(m)}(#{x}) }" }
      when Prism::EmbeddedStatementsNode
        return if !shown? || n.statements.nil? || (n.statements.body.size == 1 && text_literal?(n.statements.body[0]))

        spell(n) { padded(n, "\#{#{helper(:text)}((#{text(n.statements)}", "))}") }
      when Prism::EmbeddedVariableNode then spell(n) { "\#{#{helper(:text)}(#{n.variable.slice})}" } if shown?
      end
    end

    def call(n)
      as = n.arguments&.arguments || []
      return named(n) if @owned.include?(n.name) && as.empty? && n.block.nil?
      raise GiveUp if TEXTS.include?(n.name) && (n.block || as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } })
      return unless shown?

      case n.name
      when :to_s, :inspect
        # 自分では定義していないほうも、配列や Hash の中身では自分の定義を呼ぶ
        named(n) if as.empty? && n.block.nil?
      when :puts, :print, :p
        raise GiveUp if n.receiver
        return if as.empty? || as.all? { |a| text_literal?(a) }
        raise GiveUp if n.block || as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } }

        if n.name == :p
          spell(n) { as.size == 1 ? "#{helper(:p)}(#{text(as[0])})" : "[#{as.map { text(_1) }.join(", ")}].each { |v| #{helper(:p)}(v) }" }
        else
          # 1つずつ、to_s を呼んでは書く。書く間に to_s が何かを書いても、例外を投げても、順が変わらない
          spell(n) { "#{helper(n.name == :puts ? :puts_all : :print_all)}([#{as.map { text(_1) }.join(", ")}])" }
        end
      when :join
        raise GiveUp unless n.receiver && n.block.nil? && !n.safe_navigation? && as.size <= 1 && as.none?(Prism::SplatNode)

        spell(n) { "#{helper(:join)}(#{["(#{text(n.receiver)})", *as.map { text(_1) }].join(", ")})" }
      when *BLOCK_TEXTS then raise GiveUp if n.block || (as.size > 1 && !text_literal?(as[1]))
      when :String then raise GiveUp if n.receiver.nil?
      when :*, :% then raise GiveUp unless number?(n.receiver) || number?(as[0]) || in_stand_in?(n)
      end
    end

    # StructBasePass などが入れた、親の代わりのクラスの中か。`%` は数にだけ使う
    def in_stand_in?(n) = enclosing(n, Prism::ClassNode)&.name.to_s.end_with?("#{PREFIX}base")
    def number?(x) = x.is_a?(Prism::IntegerNode) || x.is_a?(Prism::FloatNode)
    def text_literal?(x) = x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode)

    # `x.name`・`name`
    def named(n)
      m = n.name
      raise GiveUp if n.safe_navigation?

      r = n.receiver
      return if text_literal?(r)

      if r.nil? || r.is_a?(Prism::SelfNode)
        k = self_class(n)
        return if k.nil?

        return spell(n) { "self.#{own(m)}" } if owner(k, m)
        return if children(k).none? { |c| owner(c, m) }

        return spell(n) { "#{helper(m)}(self)" }
      end
      if r.is_a?(Prism::ConstantReadNode) && (@spaces.key?(r.name) || CORE_NAMES.include?(r.name))
        spell(n) { "#{text(r)}.#{own(m)}" } if owner(r.name, m)
      else
        spell(n) { "#{helper(m)}((#{text(r)}))" }
      end
    end

    # n の self がクラス・モジュールなら、その名前
    def self_class(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      case d
      when nil then nil
      when Prism::DefNode
        k = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        return if k.nil?
        return k.name if d.receiver.is_a?(Prism::SelfNode) || enclosing(d, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::SingletonClassNode)
        raise GiveUp if d.receiver || (k.is_a?(Prism::ModuleNode) && code.match?(/\bextend\b/n))
      when Prism::SingletonClassNode then raise GiveUp
      else d.name
      end
    end

    def parent_of(k) = @spaces[k]&.filter_map { |c| c.superclass if c.is_a?(Prism::ClassNode) }&.first&.then { |s| s.is_a?(Prism::ConstantReadNode) ? s.name : raise(GiveUp) }

    # クラスの値 k の m を定義したクラス（自分か、いちばん近い上のクラス）
    def owner(k, m)
      seen = []
      while k && !seen.include?(k)
        return k if @defs.key?(k) && @defs[k].key?(m)

        seen << k
        k = parent_of(k)
      end
    end

    # k の下のクラス（このファイルのもの）
    def children(k)
      ones = @spaces.keys.select { |c| c != k && parent_of(c) == k }
      ones + ones.flat_map { |c| children(c) }
    end

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n) || in_heredoc?(n)

      @spelled = true
      @edits[n] = body
    end

    # --- 足す関数 ---

    def helper(kind) = "#{PREFIX}class_#{kind}"

    # name だけなら、to_s などの関数は要らない
    def helpers = [*(:name if @owned.include?(:name)), *(:items if @items), *(%i[to_s inspect p text show join puts puts_all print_all] if shown?)].map { "#{helper_text(_1)}; " }.join.b

    # クラスの値 k の m を、自分の定義で答える枝
    def branches(m) = @spaces.keys.select { |c| value?(c) }.filter_map { |c| "#{class_value_test("k", c, @spaces[c][0].is_a?(Prism::ModuleNode), renamed: true)} ? #{c}.#{own(m)} : " if owner(c, m) }.join

    # c が値になりうるか。クラスは、`x.class` などからも値になる
    def value?(c)
      return true unless (ms = @spaces[c])[0].is_a?(Prism::ModuleNode)

      @nodes.grep(Prism::ConstantReadNode).any? { |r| r.name == c && !(@parent[r].is_a?(Prism::CallNode) && r.equal?(@parent[r].receiver)) && !@parent[r].is_a?(Prism::ModuleNode) } ||
        ms.any? { |m| descendants(m).any? { |x| x.is_a?(Prism::SelfNode) && !@parent[x].is_a?(Prism::DefNode) } || descendants(m).any? { |x| x.is_a?(Prism::CallNode) && x.receiver.nil? && @owned.include?(x.name) } }
    end

    # 組み込みのクラスの name は凍結した文字列。frozen? を尋ねるファイルでは、意味論が答えられるように、同じ中身の凍結した文字列を作る
    def frozen_name
      return "k.name" if !code.match?(/\bfrozen\?/n) || code.match?(/\b(?:equal\?|object_id|__id__|compare_by_identity)/n)

      "(n = k.name; n.is_a?(String) && (k.class == Class || k.class == Module) ? \"\#{n}\".freeze : n)"
    end

    def helper_text(kind)
      name = helper(kind)
      stop = ->(what) { "#{PREFIX}out_of_model(\"#{what} of a class that does not return a String\")" }
      case kind
      when :name then "def #{name}(k) = #{branches(:name)}#{frozen_name}"
      when :to_s then "def #{name}(k) = #{branches(:to_s)}k.is_a?(Array) || k.is_a?(Hash) ? #{helper(:inspect)}(k) : k.to_s"
      when :inspect
        # 自分を含む配列と Hash は `[...]`・`{...}`
        "$#{name} = []; def #{name}_in(r, s); return s if $#{name}.any? { |v| v.equal?(r) }; begin; $#{name}.push(r); yield; ensure; $#{name}.pop; end; end; " \
          "def #{name}_of(k); t = #{name}(k); t.is_a?(String) ? t : #{stop.("inspect")}; end; " \
          "def #{name}_key(k); return \"\#{#{name}_of(k)} => \" unless k.is_a?(Symbol); s = k.inspect; s.end_with?(\"=\") || !s.match?(/\\A:(?:\"|[A-Za-z_]|[^\\x00-\\x7f])/) ? k.to_s.inspect + \": \" : s[1..] + \": \"; end; " \
          "def #{name}(k) = #{branches(:inspect)}k.is_a?(Array) ? #{name}_in(k, \"[...]\") { \"[\" + k.map { |v| #{name}_of(v) }.join(\", \") + \"]\" } : " \
          "k.is_a?(Enumerator) ? #{stop.("an Enumerator, which may show the inspect").sub(" of a class that does not return a String", " of a class")} : k.is_a?(Hash) ? (k.empty? ? \"{}\" : #{name}_in(k, \"{...}\") { \"{\" + k.map { |a, b| #{name}_key(a) + #{name}_of(b) }.join(\", \") + \"}\" }) : k.inspect"
      when :p then "def #{name}(v); print(#{helper(:inspect)}_of(v), \"\\n\"); v; end"
      when :text then "def #{name}(k); return k if k.is_a?(String); t = #{helper(:to_s)}(k); t.is_a?(String) ? t : #{stop.("to_s")}; end"
      when :puts
        "def #{name}(v); return puts(#{helper(:text)}(v)) unless v.is_a?(Array); return puts(\"[...]\") if $#{name}.any? { |x| x.equal?(v) }; begin; $#{name}.push(v); v.each { |x| #{name}(x) }; ensure; $#{name}.pop; end; nil; end; $#{name} = []"
      when :puts_all then "def #{name}(xs); xs.each { |x| #{helper(:puts)}(x) }; nil; end"
      when :print_all then "def #{name}(xs); xs.each { |x| print(#{helper(:text)}(x)) }; nil; end"
      when :items then "def #{name}(v) = v.is_a?(Array) || v.is_a?(Range) ? v : #{PREFIX}out_of_model(\"a block made of a Symbol for a receiver that is not an Array\")"
      # 区切りの文字列は、中身の to_s を呼ぶ前に確かめられる
      when :join then "def #{name}(v, *s); [\"\"].join(*s) if v.is_a?(Array) && !v.empty?; #{helper(:show)}(v).join(*s); end"
      when :show then "$#{name} = []; def #{name}(k); return #{helper(:text)}(k) unless k.is_a?(Array); raise(ArgumentError, \"recursive array join\") if $#{name}.any? { |x| x.equal?(k) }; begin; $#{name}.push(k); k.map { |v| #{name}(v) }; ensure; $#{name}.pop; end; end"
      end
    end
  end
end
