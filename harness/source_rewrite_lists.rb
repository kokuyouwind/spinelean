# frozen_string_literal: true

require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_list_changes"
require_relative "source_rewrite_list_values"

module SourceRewrite
  # メソッドの一覧と、クラスがメソッドを持つかの問い（`C.instance_methods(false)`・`C.method_defined?(:f)`・`x.methods` など）を、
  # 答えの値に書き換える（docs/decisions/2026-12-24-method-table.md）。
  #
  #   p C.instance_methods(false).sort         p [:f, :g]
  #   p C.method_defined?(:f)                  p true
  #   class C; def f = 1 unless method_defined?(:f); end      class C; def f = 1; end
  #
  # 答えは、ファイルの定義と同じ名前のメソッドを、名前のないクラス（写し）に上から順に定義していって、本物の CRuby に尋ねる。
  # ファイルのコードは動かさない。写しで追えない定義（def の中の define_method、条件つきの def など）があれば、
  # それが変えうるクラスに尋ねるところは書き換えない（source_rewrite_list_changes.rb）。変えうるクラスがわからなければ、何も書き換えない。
  # 値にしたクラスに尋ねる形は source_rewrite_list_values.rb。
  class ListPass < Pass
    include Prelude
    include ListValues
    include ListChanges
    include CoreFacts

    WORDS = /\b(?:#{(LISTS + ASKS.map { _1.to_s.chomp("?") }).join("|")})\b/n
    # メソッドの表を変える呼び出し
    CHANGING = %i[attr attr_reader attr_writer attr_accessor define_method define_singleton_method alias_method remove_method undef_method include extend prepend public private protected
                  module_function private_class_method public_class_method class_eval instance_eval class_exec module_eval module_exec instance_exec eval const_set remove_const refine using
                  singleton_class def_delegator def_delegators def_instance_delegator def_instance_delegators append_features extend_object
                  prepend_features include_all load autoload].freeze
    MAKERS = { Class: :new, Module: :new, Struct: :new, Data: :define }.freeze
    # 写しに尋ねるときに使う名前。クラスが自分で定義していたら追えない
    ASKED_WITH = %i[send public_send is_a? instance_of? hash eql? ancestors include? instance_method define_method define_singleton_method alias_method remove_method undef_method].freeze
    # 名前の値から、メソッドを呼ぶか作るもの
    BY_NAME = %i[send __send__ public_send method public_method instance_method to_proc inject reduce to_enum enum_for alias_method define_method].freeze
    # 順番によらない使い方
    UNORDERED = %i[sort include? member? size length count empty? any? none? class].freeze

    AT_ONCE = %i[each map select reject times upto downto each_with_index each_with_object filter_map flat_map find any? all? none? to_h sum sort_by group_by partition tap then inject reduce step].freeze

    # 尋ねるところ。later は、後で動くかもしれないところ（def・ブロックの中）で、from・to は、動きうる最初と最後のトップレベルの文の番号
    Query = Struct.new(:node, :later, :value, :from, :to)

    private

    def plan
      @class_asks = class_asks
      return unless code.match?(WORDS) || @class_asks.any?
      # BEGIN は、書いた場所より前に動く
      return if @nodes.any?(Prism::PreExecutionNode)
      return if @nodes.grep(Prism::DefNode).any? { |n| ((LISTS + ASKS + %i[method_added singleton_method_added inherited included extended prepended]).include?(n.name)) }

      # `method(:attr_reader)` のように名前で渡すものと、`include` などを定義し直すもの
      by_name = code.match?(/&(?!&)/n) || method_names.intersect?(BY_NAME) || @nodes.grep(Prism::CallNode).any? { |n| BY_NAME.include?(n.name) }
      return if @nodes.of(Prism::SymbolNode, Prism::DefNode).any? { |n| (n.is_a?(Prism::SymbolNode) && by_name && CHANGING.include?(n.unescaped.to_sym)) || (n.is_a?(Prism::DefNode) && CHANGING.include?(n.name)) }

      @spaces = {}
      @tops = []
      @core = Hash.new { |h, k| h[k] = {} }
      @queries = []
      @asked_in = {}.compare_by_identity
      @seen = {}.compare_by_identity
      @root.statements.body.each.with_index(1) { |s, i| statement(s, Object, []) if @at = i }
      # `defined?(private :f)` の中は動かない
      leave_changed(@nodes.select { |n| changes?(n) && !@seen[n] && enclosing(n, Prism::DefinedNode).nil? && !never_run?(n) && !dropped_block?(n) })

      @queries.each { |q| answer(q) }
      prepend_definitions { @list_helpers.join.b } if @list_helpers
    rescue GiveUp
      @edits.clear
    end

    def changes?(n)
      case n
      when Prism::DefNode, Prism::AliasMethodNode, Prism::UndefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then true
      when Prism::CallNode then CHANGING.include?(n.name) || maker?(n) || (unknown_send?(n) && !sent_to_object?(n))
      else false
      end
    end

    # `x.send(…)` が、表を変えるメソッドを呼びうるか
    def unknown_send?(n) = %i[send __send__ public_send].include?(n.name) && (as = arguments(n)).any? && !(as[0].is_a?(Prism::SymbolNode) && !CHANGING.include?(as[0].unescaped.to_sym)) && !writer_name?(as[0])

    # `"#{name}="`。表を変えるメソッドの名前は `=` で終わらない
    def writer_name?(n) = n.is_a?(Prism::InterpolatedStringNode) && (l = n.parts.last).is_a?(Prism::StringNode) && l.unescaped.end_with?("=")

    # どこからも呼ばないメソッドの中か。名前がほかに出てこず、名前を計算する呼び出しも、そういうメソッドの中にしかない
    def never_run?(n)
      d = enclosing(n, Prism::DefNode) or return false
      @idle ||= idle_defs
      @idle.include?(d)
    end

    def idle_defs
      return [] if code.match?(/\b(?:method_missing|to_sym|intern|methods)\b|:"/n)

      ds = @nodes.grep(Prism::DefNode).select { |d| enclosing(d, Prism::DefNode).nil? && !BUILTIN[d.name] && !d.name.end_with?("=") && !CoreFacts::UNWRITTEN.include?(d.name) && !HOOKS.include?(d.name) }
      inside = Set.new.compare_by_identity
      ds.each { |d| descendants(d).each { inside << _1 } }
      rest = @nodes.reject { inside.include?(_1) }
      return [] if rest.any? { |n| n.is_a?(Prism::CallNode) && (BY_NAME + %i[eval class_eval module_eval instance_eval]).include?(n.name) && !(n.arguments.nil? || literal(arguments(n)[0]) || writer_name?(arguments(n)[0])) }
      ds.select { |d| own = descendants(d); @nodes.none? { |n| !n.equal?(d) && !own.include?(n) && mentioned_names(n).include?(d.name) } }
    end

    def maker?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && MAKERS[n.receiver.name] == n.name

    def arguments(c) = c.arguments&.arguments || []

    # --- 上から順に定義する ---

    # space は写し（トップレベルなら Object）、path は外側のモジュールの名前
    def statement(s, space, path)
      case s
      when Prism::ClassNode, Prism::ModuleNode then open_space(s, path)
      when Prism::DefNode
        ask_inside(s, space, path, later: true)
        define(s, space, path)
      when Prism::AliasMethodNode
        new, old = s.new_name.unescaped.to_sym, s.old_name.unescaped.to_sym
        # 組み込みの public のメソッドの別名は、名前だけを覚える
        return seen(s) { @core[space.real][new] = :public } if space.is_a?(Core) && @core[space.real].empty? && space.real.public_method_defined?(old)

        seen(s) { change(space) { |k| k.alias_method(new, old) } }
      when Prism::UndefNode
        seen(s) { s.names.each { |x| change(space) { |k| k.undef_method(x.unescaped) } } }
      when Prism::SingletonClassNode
        raise GiveUp unless s.expression.is_a?(Prism::SelfNode) && space != Object && !space.is_a?(Core)

        seen(s) { body(s, space.singleton_class, path) }
      when Prism::ConstantWriteNode
        maker?(s.value) ? make(s, path) : ask_inside(s, space, path)
      when Prism::IfNode, Prism::UnlessNode then condition(s, space, path)
      when Prism::CallNode then call(s, space, path)
      else ask_inside(s, space, path)
      end
    end

    # 中の、まだ見ていない問いを集める
    def ask_inside(n, space, path, later: false)
      visit = lambda do |x, late|
        x.compact_child_nodes.each { |c| visit.(c, late || x.is_a?(Prism::LambdaNode) || x.is_a?(Prism::DefNode) || x.is_a?(Prism::PostExecutionNode) || (x.is_a?(Prism::BlockNode) && !at_once?(x))) }
        next unless x.is_a?(Prism::CallNode) && ((LISTS + ASKS).include?(x.name) || @class_asks.include?(x))

        v = value(x, late && later_def?(x) ? nil : space, path)
        @asked_in[x] = space
        @queries << Query.new(x, late, v, *(late ? runs(x) : [0, 0])) if v
      end
      visit.(n, later)
      changed_later
    end

    # 組み込みのメソッドが、その場で回すブロックか
    def at_once?(b)
      c = @parent[b]
      c.is_a?(Prism::CallNode) && c.receiver && AT_ONCE.include?(c.name) && !code.match?(/\blazy\b|\bLazy\b/n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == c.name }
    end

    def later_def?(x) = !enclosing(x, Prism::DefNode).nil?

    def seen(n)
      @seen[n] = true
      yield
      changed_later
    end

    # 後で動くかもしれないところの問いは、これから先のどの時点でも同じ答えであること
    def changed_later
      return if @quiet

      @queries.each do |q|
        next if !q.later || q.value == :unknown

        # はじめて動く前と、最後に動いた後の変わり方は、答えに関わらない
        next if @at > q.to

        now = value(q.node, nil, q.value.path)
        q.value = @at < q.from ? now || :unknown : merged(q.value, now)
      end
    end

    def body(n, space, path)
      stmts = n.body
      return if stmts.nil?
      raise GiveUp unless stmts.is_a?(Prism::StatementsNode)

      outer, @default = @default, :public
      stmts.body.each { |s| statement(s, space, path) }
      @default = outer
    end

    def open_space(c, path)
      full = c.constant_path.is_a?(Prism::ConstantReadNode) ? [*path, c.name].join("::") : c.constant_path.slice
      @seen[c] = true
      k = @spaces[full]
      if k.nil?
        real = path.empty? && Object.const_defined?(full) && core?(full) ? Object.const_get(full) : nil
        k = if real.is_a?(Module) then Core.new(real)
            elsif c.is_a?(Prism::ModuleNode) then Module.new
            else Class.new(superclass(c, path))
            end
        @spaces[full] = k
      end
      ask_inside(c.superclass, Object, path) if c.is_a?(Prism::ClassNode) && c.superclass
      outer, @quiet = @quiet, @quiet || quiet?(c)
      body(c, k, [*path, c.name])
      @quiet = outer
      changed_later
    end

    # この CRuby が起動したときから持つ名前か（harness が読み込んだものではなく）
    def core?(name) = CORE_NAMES.include?(name.to_sym) || %w[Object Kernel Module].include?(name)

    def superclass(c, path)
      return Object if c.superclass.nil?
      return built(c.superclass, path) if maker?(c.superclass)

      k = resolve(c.superclass, path)
      raise GiveUp unless k.is_a?(Class) && k != BasicObject

      k
    end

    # `C = Struct.new(:a)`・`C = Class.new(P) do … end`
    def make(s, path)
      return @seen[s.value] = true if only_made?(s)

      k = built(s.value, path)
      @spaces[[*path, s.name].join("::")] = k
      body(s.value.block, k, path) if s.value.block.is_a?(Prism::BlockNode)
      changed_later
    end

    def built(v, path)
      @seen[v] = true
      as = arguments(v)
      case v.receiver.name
      when :Class
        up = as.empty? ? Object : resolve(as[0], path)
        raise GiveUp unless up.is_a?(Class) && as.size < 2

        Class.new(up)
      when :Module then Module.new
      else
        as = as.reject { _1.is_a?(Prism::KeywordHashNode) }
        raise GiveUp unless as.any? && as.all? { _1.is_a?(Prism::SymbolNode) }

        Object.const_get(v.receiver.name).public_send(v.name, *as.map { _1.unescaped.to_sym })
      end
    end

    # 定数の指す写しか、組み込みのクラス。わからなければ nil
    def resolve(n, path)
      return nil unless n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)

      name = n.slice.delete_prefix("::")
      return nil unless name.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/)

      path.size.downto(0) do |i|
        full = [*path.first(i), name].join("::")
        return @spaces[full] if @spaces[full]
      end
      return nil if @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).any? { |x| (x.is_a?(Prism::ConstantWriteNode) || x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.name.to_s == name.split("::").last }

      head = name[/\A\w+/]
      core?(head) && Object.const_defined?(name) && Object.const_get(name).is_a?(Module) ? Object.const_get(name) : nil
    end

    # 写し k の表を変える。組み込みのクラスに足すのは def だけ。名前を持つのは、写しでなく本物のクラス（変えると、この処理系が壊れる）
    def change(k)
      raise GiveUp if k.is_a?(Core) || k.name

      yield k
    rescue NameError, ArgumentError, TypeError
      # この行で例外になるプログラム
      raise GiveUp
    end

    def define(d, space, path)
      @seen[d] = true
      if d.receiver
        k = d.receiver.is_a?(Prism::SelfNode) ? space : resolve(d.receiver, path)
        raise GiveUp if k.nil? || k == Object || k.is_a?(Core) || k.name || ASKED_WITH.include?(d.name)

        # 写しの `==` なども、これに置き換わる
        k.define_singleton_method(d.name) { |*| }
      elsif space == Object then @tops << d.name
      elsif space.is_a?(Core) then @core[space.real][d.name] = @default == true ? :private : @default
      else add(space, d.name)
      end
      changed_later
    end

    def add(k, name)
      k.define_method(name) {}
      hidden = %i[initialize initialize_copy initialize_clone initialize_dup respond_to_missing?].include?(name)
      if @default == :module_function
        k.define_singleton_method(name) { |*| }
        k.send(:private, name)
      else
        k.send(hidden ? :private : @default, name)
      end
    end

    def call(s, space, path)
      return ask_inside(s, space, path) unless changes?(s) && !(maker?(s) && s.receiver)

      name = s.name
      as = arguments(s)
      ask_inside(s.block, space, path) if s.block
      # `extend M` は main だけ、`C.include(M)`・`C.extend(M)` は C を変える
      target = s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode) ? space : resolve(s.receiver, path)
      return @seen[s] = true if target == Object && name == :extend && s.receiver.nil?

      raise GiveUp if target.nil?
      if target == Object
        # トップレベルの `private` は、もともと private な def に効く
        raise GiveUp unless name == :private

        as.each { |a| statement(a, space, path) if a.is_a?(Prism::DefNode) }
        return @seen[s] = true
      end

      seen(s) { directive(s, name, as, target, path) }
    end

    def directive(s, name, as, k, path)
      case name
      when :public, :private, :protected, :module_function
        raise GiveUp unless s.receiver.nil?
        return @default = name if as.empty?

        names = as.flat_map { |a| listed(a, k, path) }
        return names.each { |x| @core[k.real][x] = name } if k.is_a?(Core) && names.all? { @core[k.real][_1] }

        change(k) { |c| names.each { |x| c.send(name, x) } }
      when :private_class_method, :public_class_method
        names = as.flat_map { |a| listed(a, k, path) }
        change(k) { |c| names.each { |x| c.send(name, x) } }
      when :attr_reader, :attr_writer, :attr_accessor
        names = as.flat_map { |a| listed(a, k, path) }
        made = names.flat_map { |x| { attr_reader: [x], attr_writer: [:"#{x}="], attr_accessor: [x, :"#{x}="] }[name] }
        return made.each { |x| @core[k.real][x] = @default } if k.is_a?(Core)

        change(k) { |c| made.each { |x| add(c, x) } }
      when :define_method
        x = literal(as[0]) || raise(GiveUp)
        change(k) { |c| add(c, x) }
      when :define_singleton_method
        x = literal(as[0]) || raise(GiveUp)
        raise GiveUp if ASKED_WITH.include?(x)

        change(k) { |c| c.define_singleton_method(x) { |*| } }
      when :alias_method
        new, old = as.map { literal(_1) }
        raise GiveUp unless new && old && as.size == 2

        change(k) { |c| c.alias_method(new, old) }
      when :remove_method, :undef_method
        names = as.map { literal(_1) || raise(GiveUp) }
        change(k) { |c| names.each { |x| c.send(name, x) } }
      when :include, :extend, :prepend
        raise GiveUp if as.empty?

        mods = as.map { |a| a.is_a?(Prism::SelfNode) && name == :extend && k.instance_of?(Module) ? k : resolve(a, path) }
        raise GiveUp unless mods.all? { |m| m.instance_of?(Module) } && !mods.include?(Kernel)

        change(k) { |c| c.send(name, *mods) }
      else raise GiveUp
      end
    end

    def literal(n) = n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) ? n.unescaped.to_sym : nil

    # `private def f`・`private :f, :g`・`private attr_reader :a`・`private %i[f g]` の名前
    def listed(a, k, path)
      return [literal(a)] if literal(a)

      case a
      when Prism::DefNode
        outer, @default = @default, :public
        statement(a, k, path)
        @default = outer
        [a.name]
      when Prism::ArrayNode then a.elements.map { literal(_1) || raise(GiveUp) }
      when Prism::CallNode
        raise GiveUp unless a.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(a.name)

        call(a, k, path)
        arguments(a).map { literal(_1) || raise(GiveUp) }.flat_map { |x| { attr_reader: [x], attr_writer: [:"#{x}="], attr_accessor: [x, :"#{x}="] }[a.name] }
      else raise GiveUp
      end
    end

    # 問いだけで決まる条件は、通るほうだけを残す
    def condition(s, space, path)
      parts = [s.statements, s.is_a?(Prism::IfNode) ? s.subsequent : s.else_clause]
      unless parts.compact.any? { |x| descendants(x).any? { |n| changes?(n) } }
        return ask_inside(s, space, path)
      end

      holds = truth(s.predicate, space, path)
      # どちらを通るかわからない定義は、変えうるクラスだけを見る
      return ask_inside(s, space, path) if holds.nil?
      raise GiveUp if (s.is_a?(Prism::IfNode) && s.subsequent.is_a?(Prism::IfNode)) || !@parent[s].is_a?(Prism::StatementsNode) || heredocs_in?(s)

      holds = !holds if s.is_a?(Prism::UnlessNode)
      taken, dead = holds ? parts : parts.reverse
      descendants(dead).each { |n| @seen[n] = true } if dead
      taken = taken.statements if taken.is_a?(Prism::ElseNode)
      taken&.body&.each { |x| statement(x, space, path) }
      @edits[s] = -> { taken ? padded(s, taken) : space == Object ? "nil#{blank_lines(s)}" : blank_lines(s) }
    end

    def blank_lines(n) = "\n" * n.slice.b.count("\n")

    # taken の前後にあった改行を残す
    def padded(s, taken)
      from, to = s.location.start_offset, s.location.end_offset
      a, b = taken.location.start_offset, taken.location.end_offset
      lines = ->(x, y) { "\n" * @src.byteslice(x, y - x).count("\n") }
      "#{lines.(from, a)}#{render(a, b, [taken])}#{lines.(b, to)}"
    end

    def truth(n, space, path)
      case n
      when Prism::TrueNode then true
      when Prism::FalseNode, Prism::NilNode then false
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? truth(n.body.body[0], space, path) : nil
      when Prism::AndNode, Prism::OrNode
        a, b = truth(n.left, space, path), truth(n.right, space, path)
        a.nil? || b.nil? ? nil : n.is_a?(Prism::AndNode) ? a && b : a || b
      when Prism::CallNode
        return (v = truth(n.receiver, space, path)).nil? ? nil : !v if n.name == :! && n.arguments.nil?

        v = value(n, space, path)
        v && [true, false].include?(v.result) ? v.result : nil
      end
    end

    # --- 答え ---

    # 尋ねる呼び出し n の答え。space は、受け手を書かないときの self（わからなければ nil）
    def value(n, space, path)
      return nil if n.block
      return responds(n, space, path) if n.name == :respond_to?

      as = arguments(n)
      if ASKS.include?(n.name)
        k = receiver(n, space, path) or return by_class(n, path)
        inherit = as.size < 2 || (as[1].is_a?(Prism::TrueNode) ? true : as[1].is_a?(Prism::FalseNode) ? false : (return nil))
        return nil unless as.size.between?(1, 2)
        return Answer.new(asked(k, n.name, literal(as[0]), inherit), false, path) if literal(as[0])
        return nil if as[0].is_a?(Prism::SplatNode) || constant?(as[0])

        # 値で決まる名前は、当てはまる名前の並びにあるかに直す
        names = every(k, n.name, inherit) or return nil
        return Answer.new([:one_of, names.sort], false, path)
      end

      return nil unless as.size < 2
      own = as[0].is_a?(Prism::FalseNode)
      return nil unless as.empty? || own || as[0].is_a?(Prism::TrueNode)

      listed_methods(n, own, space, path)
    end

    def receiver(n, space, path)
      return space.nil? || space == Object ? nil : space if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      resolve(n.receiver, path)
    end

    def asked(k, name, m, inherit)
      real = k.is_a?(Core) ? k.real : k
      raise GiveUp if name.start_with?("private") && @tops.include?(m)

      ups = inherit ? real.ancestors : [real]
      if (own = ups.find { @core[_1][m] })
        # 開いたクラスより前に見つかるものがないこと
        raise GiveUp unless ups.take_while { _1 != own }.none? { |u| u.instance_methods(false).include?(m) || u.private_instance_methods(false).include?(m) }

        v = @core[own][m]
        return { method_defined?: v != :private, public_method_defined?: v == :public, private_method_defined?: v == :private, protected_method_defined?: v == :protected }[name]
      end
      out = real.public_send(name, m, inherit)
      raise GiveUp if out && !builtin_or_own?(real, m)

      out
    end

    # harness が読み込んだライブラリのメソッドではないか
    def builtin_or_own?(k, m)
      f = k.instance_method(m)
      at = f.source_location
      # json などの拡張ライブラリのメソッドには、場所がない
      return f.owner.name.nil? || core?(f.owner.name[/\A\w+/]) if at.nil?

      at[0] == __FILE__ || at[0].start_with?("<internal:")
    end

    def every(k, name, inherit)
      return nil if k.is_a?(Core) || k.ancestors.any? { @core.key?(_1) && !@core[_1].empty? } || (name.start_with?("private") && inherit)

      kinds = { method_defined?: %i[public protected], public_method_defined?: [:public], private_method_defined?: [:private], protected_method_defined?: [:protected] }[name]
      kinds.flat_map { |v| k.public_send(:"#{v}_instance_methods", inherit) }.select { |m| builtin_or_own?(k, m) }
    end

    def listed_methods(n, own, space, path)
      if %i[methods singleton_methods].include?(n.name)
        k = receiver(n, space, path)
        if k
          return nil if k.is_a?(Core) || k == Object || (n.name == :methods && !own)

          names = k.singleton_methods(!own)
          return nil if k.name

          return Answer.new(names, false, path)
        end
        c = instance_class(n.receiver, path) or return nil
        return Answer.new([], false, path) if n.name == :singleton_methods || own

        return listed_names(c, :instance_methods, false, path)
      end
      k = receiver(n, space, path) or return by_class(n, path)
      listed_names(k, n.name, own, path)
    end

    def listed_names(k, name, own, path)
      return nil if k.is_a?(Core) || k.ancestors.any? { @core.key?(_1) && !@core[_1].empty? } || (name == :private_instance_methods && !own)

      names = k.public_send(name, !own)
      return nil if own && k.name

      # 組み込みのものを継がないモジュールの一覧は、継いだものを入れても、ファイルの定義だけで決まる
      Answer.new(names.select { |m| builtin_or_own?(k, m) }, !own && !(k.instance_of?(Module) && k.ancestors.all? { _1.name.nil? }), path)
    end

    # `C.new` か、それを1度だけ代入した変数の、クラス C
    def instance_class(r, path)
      if r.is_a?(Prism::LocalVariableReadNode)
        writes = @nodes.select { |w| w.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) && w.name == r.name }
        return nil unless writes.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && @nodes.none? { |p| p.class.name.include?("Parameter") && p.respond_to?(:name) && p.name == r.name }
        # その値だけのメソッド
        return nil if @nodes.of(Prism::DefNode, Prism::CallNode).any? { |x| x.is_a?(Prism::DefNode) && x.receiver && !x.receiver.is_a?(Prism::SelfNode) || (x.is_a?(Prism::CallNode) && %i[extend define_singleton_method singleton_class instance_eval].include?(x.name) && x.receiver) || (x.is_a?(Prism::CallNode) && unknown_send?(x)) }

        r = writes[0].value
      end
      return nil unless r.is_a?(Prism::CallNode) && r.name == :new && r.block.nil? && (k = resolve(r.receiver, path)).is_a?(Class) && k.name.nil?

      k
    end

    def answer(q)
      v = q.value
      return if v == :unknown || inside_edit?(q.node)
      return by_class_edit(q.node, v.result[1]) if v.result.is_a?(Array) && v.result[0] == :by_class

      # 受け手を評価しないので、`C.new` は、作るときに何も起きないものだけ
      return if q.node.receiver.is_a?(Prism::CallNode) && !plain_new?(q.node.receiver, v.path)
      return @edits[q.node] = -> { v.result.to_s } if [true, false].include?(v.result)
      return dynamic(q.node, v.result[1]) if v.result[0] == :one_of && v.result[1].is_a?(Array)

      whole(q.node, v)
    end

    # 通らない枝の中か
    def inside_edit?(n)
      up = n
      while (up = @parent[up])
        return true if @seen[up] && (up.is_a?(Prism::StatementsNode) || up.is_a?(Prism::ElseNode))
      end
      false
    end

    def plain_new?(n, path) = arguments(n).empty? && (k = resolve(n.receiver, path)).is_a?(Class) && !@nodes.grep(Prism::DefNode).any? { |d| %i[initialize new].include?(d.name) } && !k.name

    def dynamic(n, names)
      a, t = arguments(n)[0], temp
      list = "[#{names.map { _1.to_s.inspect }.join(", ")}]"
      @edits[n] = -> { "((#{t} = #{text(a)}).is_a?(Symbol) || #{t}.is_a?(String) ? #{list}.include?(#{t}.to_s) : raise(TypeError, \"\#{#{t}.inspect} is not a symbol nor a string\"))" }
    end

    # 並び v を値にする、いちばん外の式を探して、答えに置き換える
    def whole(n, v)
      names, sorted, mixed = v.result, false, v.builtin
      n = unwrapped(n)
      while (up = @parent[n]).is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.block.nil?
        as = arguments(up)
        case up.name
        when :sort
          break unless as.empty? && !mixed

          names, sorted = names.sort, true
        when :include?, :member?
          m = as.size == 1 && as[0].is_a?(Prism::SymbolNode) ? as[0].unescaped.to_sym : break
          return @edits[up] = -> { names.include?(m).to_s }
        when :size, :length, :count
          break unless as.empty? && !mixed

          return @edits[up] = -> { names.size.to_s }
        when :empty? then return @edits[up] = -> { names.empty?.to_s }
        when :-, :&
          other = as[0]
          w = other.is_a?(Prism::CallNode) && LISTS.include?(other.name) ? (@queries.find { _1.node.equal?(other) }&.value) : nil
          break unless w.is_a?(Answer) && w.result.is_a?(Array)

          names = names.public_send(up.name, w.result)
          mixed &&= up.name == :& && w.builtin
        else break
        end
        n = unwrapped(up)
      end
      # `X.instance_methods - …` の右は、左と一緒に消える
      return if up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && %i[- &].include?(c.name) && @queries.any? { |q| descendants(c.receiver).any? { _1.equal?(q.node) } }
      return if mixed || (names.size > 1 && !sorted && !unordered_value?(n))

      @edits[n] = -> { "[#{names.map(&:inspect).join(", ")}]" }
    end

    # `(e)` は e と同じ
    def unwrapped(n)
      n = @parent[@parent[n]] while @parent[n].is_a?(Prism::StatementsNode) && @parent[n].body.size == 1 && @parent[@parent[n]].is_a?(Prism::ParenthesesNode)
      n
    end

    def unordered_use?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.block.nil? && UNORDERED.include?(up.name)
    end
  end
end
