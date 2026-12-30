# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # `Pt = Struct.new(:x)` の Pt は自分の new を持つので、`def Pt.new` はそれを置き換え、中の super はクラスを作る Struct.new になる
  module RecordSupers
    private

    def record_supers
      made = ->(v) { v.is_a?(Prism::CallNode) && v.receiver&.slice&.match?(/\A(::)?(Struct|Data)\z/) && v.name == (v.receiver.slice.end_with?("Data") ? :define : :new) }
      records = @nodes.grep(Prism::ConstantWriteNode).select { made.(_1.value) }.map(&:name)
      @nodes.grep(Prism::DefNode).select { |d| d.name == :new }.flat_map do |d|
        home = @parent[@parent[d]]
        next [] unless d.receiver || home.is_a?(Prism::SingletonClassNode)

        c = d.receiver.is_a?(Prism::ConstantReadNode) ? d.receiver : home
        c = @parent[@parent[c]] if c.is_a?(Prism::SingletonClassNode)
        next [] unless c.is_a?(Prism::BlockNode) ? made.(@parent[c]) : c.respond_to?(:name) && records.include?(c.name)

        descendants(d).select { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) }
      end
    end
  end

  # クラスが自分で定義する `new`・`allocate` と、`initialize` を動かさない `C.allocate` を、別の名前のクラスの関数に書き換える
  # （docs/decisions/2026-12-24-own-new.md）。意味論の `C.new` は、いつも組み込みの new。
  #
  #   class C                                    class C
  #     def self.new(n) = super(n.to_s)            def self.__sr_new(n) = new(n.to_s)
  #   end                                        end
  #   C.new(1)                                   C.__sr_new(1)
  #   k.new(1)                                   ((t = k).respond_to?(:__sr_new) ? t.__sr_new(1) : t.new(1))
  #
  # `C.allocate` は、`initialize` の本体を飛ばす印を立てて作る。
  #
  #   class C                                    class C
  #     def initialize(a) = @a = a                 def initialize(a); unless $__sr_bare; @a = a; end; end
  #                                                def self.__sr_allocate = ($__sr_bare = true; t = new(nil); $__sr_bare = false; t)
  class OwnNewPass < Pass
    include MethodTable
    include RecordSupers
    include OneLine

    NAMES = { new: "#{PREFIX}new", allocate: "#{PREFIX}allocate" }.freeze
    BARE = "$#{PREFIX}bare"
    # 付け替えた名前が見えるもの
    SEEN = /\b(?:methods|singleton_methods|singleton_class|singleton_method|define_singleton_method|method_defined\?|instance_methods|define_method|method_missing|respond_to_missing\?|__method__|caller|caller_locations|backtrace|full_message|refine|using|TracePoint|ObjectSpace|eval|class_eval|class_exec|binding|const_missing|prepend|Marshal|BasicObject)(?!\w)/n

    private

    def plan
      own_names
      record_supers.each { |s| @edits[s] = -> { "#{PREFIX}out_of_model(\"super in a new of a Struct\")".b + blank(s) } }
    end

    def own_names
      @own = NAMES.keys.to_h { |m| [m, owners(m)] }
      bare = @nodes.grep(Prism::CallNode).any? { |n| calls?(n, :allocate) && (kind = receiver_kind(n)) != :other && !(kind.is_a?(Symbol) && !spaces[kind]) }
      return if @own.values.all?(&:empty?) && !bare

      raise GiveUp if @nodes.of(Prism::AliasMethodNode, Prism::CallNode).any? { |n| renamed_new?(n) }
      raise GiveUp if code.match?(SEEN) || named_elsewhere? || other_self? || @own.values.flat_map(&:keys).any? { |k| CORE_NAMES.include?(k) }
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| (%i[respond_to? class].include?(d.name) || HOOK_DEFS.include?(d.name)) }

      @tails = Hash.new { |h, k| h[k] = [] }
      @own.each { |m, defs| defs.each { |c, ds| definitions(m, c, ds) } }
      joined = @nodes.of(Prism::StatementsNode).flat_map { |b| makes(b) }
      @nodes.each { |n| NAMES.each_key { |m| call(n, m) if calls?(n, m) && joined.none? { _1.equal?(n) } } }
      raw_allocates if @bare_used
      @tails.each { |c, texts| open_body(c, texts) }
    rescue GiveUp
      @edits.clear
    end

    # クラスの関数の中の `o = allocate; o.send(:initialize, 1); …` は、組み込みの new と同じ。書き換えた allocate の並び
    def makes(body)
      body.body.each_cons(3).filter_map do |w, s, _|
        next unless w.is_a?(Prism::LocalVariableWriteNode) && (a = w.value).is_a?(Prism::CallNode) && a.name == :allocate && a.arguments.nil? && a.block.nil? && (kind = receiver_kind(a)).is_a?(Array)
        next unless spaces[kind[1]][0].is_a?(Prism::ClassNode) && [kind[1], *subs(kind[1])].none? { |k| own?(:allocate, k) }
        next unless s.is_a?(Prism::CallNode) && %i[send __send__].include?(s.name) && !s.safe_navigation? && s.receiver.is_a?(Prism::LocalVariableReadNode) && s.receiver.name == w.name && s.receiver.depth.zero? && names_of(arguments(s).first(1)) == [:initialize]
        next if descendants(s).any? { |x| !x.equal?(s.receiver) && x.respond_to?(:name) && x.name == w.name } || heredocs_in?(s)
        # initialize が例外を出すと o は nil のままになるので、rescue・ensure など、この並びの外で o を読まないこと
        from, to = w.location.start_offset, body.location.end_offset
        next if (d = enclosing(w, Prism::DefNode)).nil? || descendants(d).any? { |x| x.class.name.include?("::LocalVariable") && x.name == w.name && !(from...to).cover?(x.location.start_offset) }

        @edits[a] = -> { "nil" }
        @edits[s] = -> { "#{w.name} = #{"self." if a.receiver}new(#{[*arguments(s).drop(1), (s.block if s.block.is_a?(Prism::BlockArgumentNode))].compact.map { text(_1) }.join(", ")})#{" #{text(s.block)}" if s.block.is_a?(Prism::BlockNode)}".b }
        a
      end
    end

    # `alias new f`・`alias_method :new, :f`。後の段が `def self.new` にすると、足した関数の `new(…)` がそれを呼ぶ
    def renamed_new?(n)
      n.is_a?(Prism::AliasMethodNode) && n.new_name.slice.delete_prefix(":") == "new" ||
        n.is_a?(Prism::CallNode) && n.name == :alias_method && names_of(arguments(n).first(1))&.first.to_s == "new"
    end

    # 自分で定義するクラスの名前から、その def の並び
    def owners(m)
      @nodes.grep(Prism::DefNode).select { |d| d.name == m }.group_by do |d|
        c = @parent[@parent[d]]
        single = d.receiver.is_a?(Prism::SelfNode)
        if d.receiver.nil? && c.is_a?(Prism::SingletonClassNode) && c.expression.is_a?(Prism::SelfNode)
          single = true
          c = @parent[@parent[c]]
        end
        # ふつうのインスタンスメソッドの new
        next nil if d.receiver.nil? && !single && (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ProgramNode))

        single && space?(c) && spaces[c.name]&.any? { _1.equal?(c) } ? c.name : :unknown
      end.except(nil)
    end

    # 名前の値から new・allocate を呼ぶか、聞くか
    def named_elsewhere?
      return true if @own.values.any? { _1.key?(:unknown) }

      named = @nodes.of(Prism::SymbolNode, Prism::StringNode, Prism::XStringNode).any? { |n| (n.unescaped == "allocate" || n.unescaped == "new" && @own[:new].any?) && !def_value?(n) }
      return named if @own.values.all?(&:empty?)

      named || @nodes.grep(Prism::CallNode).any? { |n| unknown_name?(n) } ||
        @nodes.any?(Prism::AliasMethodNode) && @nodes.grep(Prism::AliasMethodNode).any? { |n| NAMES.key?(n.old_name.slice.to_sym) }
    end

    # 名前の値を、文面からは決まらない式で渡すか。RespondPass が置いた関数の中では、置いたところが渡す名前だけを尋ねる
    def unknown_name?(n)
      return !names_of(arguments(n)[1, 1]) if n.receiver.nil? && n.name == RespondPass::ASK.to_sym && !generated?(n)

      %i[send __send__ public_send method respond_to?].include?(n.name) && !names_of(arguments(n).first(1)) && !(n.name == :respond_to? && enclosing(n, Prism::DefNode)&.name&.start_with?(RespondPass::ASK))
    end

    # DynamicDefPass が書いた `($__sr_1 = 2; :new)` の `:new`。def の値で、名前としては使わない
    def def_value?(n)
      ss = @parent[n]
      return false unless n.is_a?(Prism::SymbolNode) && ss.is_a?(Prism::StatementsNode) && @parent[ss].is_a?(Prism::ParenthesesNode) && ss.body.size == 2 && ss.body[1].equal?(n)

      ss.body[0].is_a?(Prism::GlobalVariableWriteNode) && ss.body[0].name.start_with?("$#{PREFIX}") && !code.match?(/\b(?:to_proc|inject|reduce|to_enum|enum_for|instance_method|define_method)\b/n) &&
        @nodes.grep(Prism::BlockArgumentNode).all? { |b| b.expression.nil? || b.expression.is_a?(Prism::SymbolNode) || own_block?(b) }
    end

    def calls?(n, m) = n.is_a?(Prism::CallNode) && n.name == m && !n.variable_call? || (n.is_a?(Prism::CallNode) && n.name == m && n.receiver.nil? && !enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?)

    # `instance_exec`・`instance_eval` のブロックの中かもしれない、受け手のない `new` があるか
    def other_self?
      evals = @nodes.grep(Prism::CallNode).select { |n| %i[instance_eval instance_exec].include?(n.name) }
      return false if evals.empty? && !code.match?(/\binstance_(?:eval|exec)\b/n)
      return true if evals.empty? || evals.any? { |n| n.name == :instance_eval && (n.block.nil? || !n.arguments.nil?) }

      @nodes.grep(Prism::CallNode).any? do |n|
        NAMES.key?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :class) && enclosing(n, Prism::BlockNode, Prism::LambdaNode)
      end
    end

    # 名前 k と、その上のクラス（近い順）。どれもこのファイルのふつうのクラスであること
    def line(k)
      (@line ||= {})[k] ||= begin
        out = [k]
        while spaces[out.last]&.first.is_a?(Prism::ClassNode) && (up = spaces[out.last].filter_map(&:superclass).first)
          raise GiveUp unless up.is_a?(Prism::ConstantReadNode) && (spaces[up.name] || up.name == :Object || CORE_ERRORS.include?(up.name)) && !out.include?(up.name)
          # 組み込みの例外クラスは、開いていなければ、new も allocate も組み込みのもの（`raise E` は、自作の new を呼ばない）
          break if up.name == :Object || !spaces[up.name]

          out << up.name
        end
        out
      end
    end

    def subs(k) = spaces.keys.select { |c| c != k && ups(c).include?(k) }

    def own?(m, k) = line(k).any? { @own[m].key?(_1) }

    # 受け手: このファイルのクラスの名前か、:other（組み込みなど）、[:self, C]（C か、その下のクラス）、nil（わからない）
    def receiver_kind(n)
      r = n.receiver
      return spaces[r.name] ? r.name : (CORE_NAMES.include?(r.name) && @nodes.none? { |w| w.class.name.match?(/::Constant\w*WriteNode/) && w.respond_to?(:name) && w.name == r.name } ? :other : nil) if r.is_a?(Prism::ConstantReadNode)
      return :other if r.is_a?(Prism::ConstantPathNode)

      k = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      # 開いた組み込みのクラスの allocate は、CoreMakerPass（source_rewrite_core_singleton.rb）が読む
      return :other if k && CORE_NAMES.include?(k.name) && (r.nil? || r.is_a?(Prism::SelfNode))

      d = enclosing(n, Prism::DefNode)
      single = d.nil? || singleton_def?(d)
      if r.nil? || r.is_a?(Prism::SelfNode)
        return r.nil? ? :other : nil if k.nil?
        return single ? [:self, k.name] : (k.is_a?(Prism::ModuleNode) ? nil : :other) if spaces[k.name]

        return nil
      end
      return [:self, k.name] if r.is_a?(Prism::CallNode) && r.name == :class && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode)) && k.is_a?(Prism::ClassNode) && spaces[k.name] && !single

      nil
    end

    # --- 定義 ---

    def definitions(m, c, ds)
      raise GiveUp if (@own[m].keys & (ups(c) + subs(c))).any? { spaces[_1][0].is_a?(Prism::ModuleNode) }

      line(c)
      ds.each do |d|
        at = d.name_loc
        @edits[d] = -> { @src.byteslice(d.location.start_offset, at.start_offset - d.location.start_offset) + NAMES[m] + render(at.end_offset, d.location.end_offset, d.compact_child_nodes) }
        supers(m, c, d)
      end
      first = spaces[c][0]
      body = body_of(first)
      stmt = body.find { |s| ds.any? { |d| s.equal?(d) || s.equal?(@parent[@parent[d]]) } }
      early = stmt ? body.take_while { !_1.equal?(stmt) } : body
      return if stmt && early.all? { quiet?(_1) }

      # 後で定義するまでは、上のクラスか組み込みのもの
      raise GiveUp unless early.all? { quiet?(_1) }
      return if first.is_a?(Prism::ModuleNode)
      return @bare_used = true if m == :allocate && line(c).drop(1).none? { @own[m].key?(_1) }

      # 足す関数の `*r` は、キーワードを Hash にしてしまう
      raise GiveUp if @nodes.of(Prism::CallNode, Prism::SuperNode).any? { |n| (calls?(n, m) || n.is_a?(Prism::SuperNode)) && arguments(n).any?(Prism::KeywordHashNode) } || @own[m].values.flatten.any? { |d| d.parameters && (d.parameters.keywords.any? || d.parameters.keyword_rest) }

      up = line(c).drop(1).any? { @own[m].key?(_1) } ? "super" : m.to_s
      block = ", &#{PREFIX}b" if @nodes.of(Prism::CallNode, Prism::SuperNode).any? { |n| (calls?(n, m) || n.is_a?(Prism::SuperNode)) && n.block } || @own[m].values.flatten.any? { _1.parameters&.block }
      @tails[first] << "def self.#{NAMES[m]}(*#{PREFIX}r#{block}) = #{up}(*#{PREFIX}r#{block})"
    end

    # `super` は、上のクラスが自分で定義していれば名前を変えた super のまま、なければ組み込みのもの
    def supers(m, c, d)
      found = descendants(d).select { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) }
      return if found.empty?
      raise GiveUp if spaces[c][0].is_a?(Prism::ModuleNode) || found.any? { !enclosing(_1, Prism::DefNode).equal?(d) }
      return if line(c).drop(1).any? { @own[m].key?(_1) }

      block = d.parameters&.block
      raise GiveUp if block.nil? && descendants(d).none?(Prism::YieldNode) && @nodes.grep(Prism::CallNode).any? { |n| calls?(n, m) && n.block } && found.any? { _1.block.nil? }
      raise GiveUp if block && block.name.nil?
      if m == :allocate
        @bare_used = true
        return found.each { |s| @edits[s] = -> { "#{BARE_NAME}()#{blank(s)}".b } }
      end

      found.each { |s| @edits[s] = -> { raw(d, s, block) } }
    end

    def raw(d, s, block)
      args = s.is_a?(Prism::ForwardingSuperNode) ? (passed_on(d) || (["*"] if d.parameters.slice == "*") || raise(GiveUp)) : arguments(s).map { text(_1) }
      args += [s.block ? (s.block.is_a?(Prism::BlockArgumentNode) ? text(s.block) : nil) : (block && "&#{block.name}")]
      tail = s.block.is_a?(Prism::BlockNode) ? " ".b + text(s.block) : ""
      "new(#{args.compact.map(&:b).join(", ")})".b + tail + "\n" * (s.slice.b.count("\n") - args.compact.join.b.count("\n") - tail.count("\n")).clamp(0, 99)
    end

    # --- 呼び出し ---

    def call(n, m)
      kind = receiver_kind(n)
      return if kind == :other

      k = kind.is_a?(Array) ? kind[1] : kind
      if m == :allocate && CORE_NAMES.include?(k)
        # 開いた組み込みのクラス。`self.class` は、このファイルのクラスの値かもしれない
        raise GiveUp if kind.is_a?(Array)

        return
      end
      if m == :allocate && kind
        return unless spaces[k][0].is_a?(Prism::ClassNode) || own?(m, k)

        raise GiveUp if arguments(n).any? && !own?(m, k)
        below = [k, *(kind.is_a?(Array) ? subs(k) : [])]
        @bare_used = true unless below.all? { own?(m, _1) } && !later?(m, k)
        return rename(n, m)
      end
      if @own[m].empty?
        # 値にしたクラスの `k.allocate`
        return unless m == :allocate && kind.nil? && n.receiver && arguments(n).empty? && n.block.nil?

        @bare_used = true
        return choose(n, m)
      end
      return rename(n, m) if kind && own?(m, k)
      return if kind && (kind.is_a?(Symbol) || subs(k).none? { own?(m, _1) })

      choose(n, m)
    end

    def later?(m, k) = line(k).any? { |c| @own[m].key?(c) && !spaces[c][0].equal?(@parent[@parent[@own[m][c][0]]]) }

    def rename(n, m)
      at = n.message_loc
      @edits[n] = -> { render(n.location.start_offset, at.start_offset, [n.receiver].compact) + NAMES[m] + render(at.end_offset, n.location.end_offset, [n.arguments, n.block].compact) }
    end

    # 受け手がどのクラスかわからない呼び出し
    def choose(n, m)
      raise GiveUp if n.safe_navigation? || n.block.is_a?(Prism::BlockNode) || n.slice.include?("\n") || descendants(n).any? { |x| x.is_a?(Prism::DefNode) || x.class.name.match?(/WriteNode|TargetNode/) }

      t = temp
      @edits[n] = lambda do
        r = n.receiver ? text(n.receiver) : "self".b
        rest = [*arguments(n), n.block].compact.map { text(_1) }.join(", ".b)
        rest = "(#{rest})".b unless rest.empty?
        "((#{asks(m, t, r)}) ? #{t}.#{NAMES[m]}#{rest} : #{m == :allocate && rest.empty? ? core_allocate(t) : "#{t}.#{m}#{rest}"})".b
      end
    end

    # 値にした組み込みのクラスの allocate。ほかの値は、意味論の対象外で止まる
    def core_allocate(t)
      made = { Array: "[]", Hash: "{}", String: "String.new", Object: "Object.new" }.reject { |k,| spaces.key?(k) }
      "#{CoreCallPass::UNALLOCATED.first(6).map { |k| "#{t} == #{k}" }.join(" || ")} ? raise(TypeError, \"allocator undefined for \#{#{t}}\") : #{made.map { |k, v| "#{t} == #{k} ? #{v} : " }.join}#{t}.allocate"
    end

    # t に入れた受け手 r が、m を自分で定義するクラスか。それらのクラスが全部できてから動く呼び出しなら、クラスどうしを比べる
    # （組み込みのクラスの respond_to? は意味論の対象外）
    def asks(m, t, r)
      # どのクラスも allocate を定義していなければ、raw_allocates が全部のクラスに足す
      ks = spaces.keys.select { |k| @own[m].empty? ? spaces[k][0].is_a?(Prism::ClassNode) && !CORE_NAMES.include?(k) : own?(m, k) }
      raise GiveUp if ks.empty?

      last = ks.map { spaces[_1][0] }.max_by { _1.location.start_offset }
      made = @root.statements.body.take_while { !_1.equal?(last) }.all? { quiet?(_1) }
      return "(#{t} = #{r}).respond_to?(:#{NAMES[m]})" unless made

      ks.each_with_index.map { |k, i| "#{k} == #{i.zero? ? "(#{t} = #{r})" : t}" }.join(" || ")
    end

    # --- 組み込みの allocate ---

    BARE_NAME = "#{PREFIX}make".freeze

    # このファイルのクラスの本体に直接書いていない initialize があるか
    def stray_init? = @nodes.grep(Prism::DefNode).any? { |d| d.name == :initialize && spaces[@parent[@parent[d]].then { |c| space?(c) ? c.name : nil }].nil? }

    # どのクラスにも、initialize の本体を飛ばして作る関数を持たせる
    def raw_allocates
      raise GiveUp if stray_init?

      spaces.each do |k, cs|
        next unless cs[0].is_a?(Prism::ClassNode) && !CORE_NAMES.include?(k)

        inits = cs.flat_map { body_of(_1) }.select { |s| s.is_a?(Prism::DefNode) && s.name == :initialize }
        inits.each { skip(_1) }
        top = line(k).size == 1
        raise GiveUp if inits.size > 1 || inits.any? && @parent[@parent[inits[0]]] != cs[0]
        raise GiveUp if ups(k).any? { |u| spaces[u].nil? && !%i[Object Comparable Enumerable Kernel].include?(u) || spaces[u]&.first.is_a?(Prism::ModuleNode) && spaces[u].any? { |c| body_of(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } } }

        first = cs[0]
        # キーワードを受け取る initialize は、クラスの名前を書いた new でないと、KeywordPass が呼び先を決められない
        near = line(k).filter_map { |c| spaces[c].flat_map { body_of(_1) }.reverse.find { |s| s.is_a?(Prism::DefNode) && s.name == :initialize } }.first
        named = near&.parameters&.keywords&.any?
        if inits.any? || top || named
          given = "#{blanks(near) if named || inits.any?}"
          t = temp
          @tails[first] << "def self.#{BARE_NAME} = (#{BARE} = true; #{t} = #{"#{k}." if named}new(#{given}); #{BARE} = false; #{t})"
        end
        @tails[first] << "def self.#{NAMES[:allocate]} = #{BARE_NAME}()" if top && (@own[:allocate][k].nil? || later?(:allocate, k))
      end
    end

    # 必須の引数の数だけの nil
    def blanks(d)
      p = d.parameters or return ""
      [*(p.requireds + p.posts).map { "nil" }, *p.optionals.map { "nil" }, *p.keywords.map { "#{_1.name}: nil" }].join(", ")
    end

    def skip(d)
      raise GiveUp if d.body.nil? ? false : !d.body.is_a?(Prism::StatementsNode)
      return if d.body.nil?

      @edits[d.body] = -> { "unless #{BARE}; ".b + inner(d.body) + "; end".b }
      return unless d.equal_loc

      from, to = d.equal_loc.start_offset, d.location.end_offset
      @edits[d] = -> { render(d.location.start_offset, from, [d.parameters].compact).rstrip + "; ".b + render(d.equal_loc.end_offset, to, [d.body]).lstrip + "; end".b }
    end

    # クラスの本体の頭に、足す関数を書く
    def open_body(c, texts)
      raise GiveUp unless c.body.nil? || c.body.is_a?(Prism::StatementsNode)

      at = (c.superclass || c.constant_path).location.end_offset
      @edits[c] = lambda do
        render(c.location.start_offset, at, [c.constant_path, c.superclass].compact) + "; ".b + texts.join("; ").b + "; " + render(at, c.location.end_offset, [c.body].compact).sub(/\A[ \t]*;/n, "")
      end
    end
  end
end
