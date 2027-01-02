# frozen_string_literal: true

require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_namespaces"

module SourceRewrite
  # メソッドの表を後から変える書き方（`undef`・`remove_method`・`prepend`）を、`def`・`include`・継承に書き換える
  # （docs/decisions/2026-12-24-method-table.md）。後の書き換えと harness/ast.rb は、`def` と `include` だけを読めばよい。
  module MethodTable
    # メソッドの置き場所・一覧・クラスの並びを見せるもの
    SHOWN = /\b(?:ancestors|included_modules|superclass|subclasses|attached_object|instance_methods|public_instance_methods|private_instance_methods|protected_instance_methods|undefined_instance_methods|methods|public_methods|private_methods|protected_methods|singleton_methods|method_defined\?|public_method_defined\?|private_method_defined\?|protected_method_defined\?|instance_method|public_instance_method|singleton_method|method|public_method|super_method|owner|define_method|define_singleton_method|method_missing|respond_to_missing\?|source_location|__method__|caller|caller_locations|backtrace|refine|using|TracePoint|set_trace_func|ObjectSpace|const_missing|remove_const|const_set|class_variable_get|class_variables|instance_eval|instance_exec|class_exec|module_exec|eval|binding|BasicObject|Ractor|Marshal|full_message|detailed_message)(?!\w)/n
    # 定義が動かすフック
    HOOK_DEFS = %i[included extended inherited prepended method_added singleton_method_added method_removed method_undefined singleton_method_removed singleton_method_undefined
                   append_features prepend_features extend_object const_missing const_added].freeze

    private

    # 可視性やクラスの並びを見せるものか、self を替えるもの（`@owner` のような変数の名前は別）
    def shown?
      code.match?(SHOWN) && @nodes.any? do |n|
        name = case n
               when Prism::CallNode, Prism::DefNode, Prism::ConstantReadNode then n.name
               when Prism::SymbolNode, Prism::StringNode then n.unescaped
               end
        name && name.to_s.b.match?(/\A#{SHOWN}\z/n)
      end
    end

    def space?(n) = n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)

    def top?(n) = @parent[@parent[n]].is_a?(Prism::ProgramNode)

    def body_of(n) = n.body.is_a?(Prism::StatementsNode) ? n.body.body : []

    def arguments(c) = c.arguments&.arguments || []

    def blank(n) = "\n" * n.slice.b.count("\n")

    # トップレベルに書いたクラス・モジュールの名前から、開き直したものも含めた、その文の並び
    def spaces
      @spaces ||= begin
        all = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { space?(_1) && _1.constant_path.is_a?(Prism::ConstantReadNode) }
        all.select { top?(_1) }.group_by(&:name).reject { |name, _| all.any? { |n| n.name == name && !top?(n) } }
      end
    end

    # 名前 name のクラスかモジュール（:class・:module）。このファイルのものか、組み込みのもの
    def kind_of(name)
      return spaces[name][0].is_a?(Prism::ClassNode) ? :class : :module if spaces[name]
      return nil if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| space?(n) && n.name == name }
      return :class if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == name && top_write?(n) && record?(n.value) }

      CORE_NAMES.include?(name) && Object.const_defined?(name) && Object.const_get(name).is_a?(Module) ? (Object.const_get(name).is_a?(Class) ? :class : :module) : nil
    end

    def top_write?(n) = @parent[@parent[n]].is_a?(Prism::ProgramNode)

    def record?(v) = v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[v.name] == v.receiver.name

    def names_of(as) = as.any? && as.all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) } ? as.map { _1.unescaped.to_sym } : nil

    # 上のクラスと、include・extend したモジュールの名前
    def ups(name, seen = [])
      return [] if seen.include?(name)

      near = (spaces[name] || []).flat_map do |c|
        mixed = body_of(c).select { |s| s.is_a?(Prism::CallNode) && %i[include prepend extend].include?(s.name) && s.receiver.nil? }.flat_map { |s| arguments(s) }
        (mixed + [c.is_a?(Prism::ClassNode) ? c.superclass : nil]).compact.map { |x| x.respond_to?(:name) && x.is_a?(Prism::ConstantReadNode) ? x.name : raise(GiveUp) }
      end
      near + near.flat_map { ups(_1, seen + [name]) }
    end

    # モジュールの中から出したクラスの名前は、元の名前に戻す
    def shown(e) = spaces.each_key.any? { _1.to_s.include?(PREFIX) } ? "#{e}.to_s.gsub(\"#{PREFIX}\", \"::\")" : e

    # rescue した例外の、メッセージのほかの中身（`e.receiver` など）を読むか。added: false なら、前の段が足した関数の中は数えない
    def error_parts_read?(added: true)
      vars = @nodes.grep(Prism::RescueNode).filter_map { |r| r.reference.name if r.reference.respond_to?(:name) }
      @nodes.grep(Prism::CallNode).any? do |n|
        next false if !added && enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX)

        %i[receiver args local_variables key].include?(n.name) &&
          (n.receiver.is_a?(Prism::GlobalVariableReadNode) || (n.receiver.is_a?(Prism::LocalVariableReadNode) && vars.include?(n.receiver.name)) || n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :exception)
      end
    end
  end

  # メソッドの名前を変えても、例外から名前が見えないかを調べる
  module CaughtErrors
    private

    # NoMethodError を受け取りうる rescue があるか
    def rescues_missing?
      return @rescues_missing unless @rescues_missing.nil?

      @rescues_missing = @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).any? do |n|
        n.is_a?(Prism::RescueModifierNode) || n.exceptions.empty? || !n.exceptions.all? { |e| other_error?(e) }
      end
    end

    # NoMethodError を受け取らない例外クラスか
    def other_error?(e)
      return false unless e.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::DefNode).none? { |d| d.name == :=== }
      return @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == e.name } if spaces[e.name]&.all?(Prism::ClassNode) && !CORE_NAMES.include?(e.name)

      CORE_ERRORS.include?(e.name) && !(NoMethodError <= Object.const_get(e.name))
    end

    # 式 e が、囲むメソッドの受け取った `&b` の、書き換えていない b か
    def block_parameter?(e)
      return false unless e.is_a?(Prism::LocalVariableReadNode) && (d = enclosing(e, Prism::DefNode))

      d.parameters&.block&.name == e.name && @nodes.of(Prism::LocalVariableWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableTargetNode).none? { |w| w.name == e.name }
    end
  end

  # トップレベルに書いた、クラスの外からの定義を、クラスを開く形に直す。
  #
  #   String.prepend(Loud)                  class String; prepend Loud; end
  #   C.send(:remove_method, :f)            class C; remove_method :f; end
  #   C.class_eval do def g = 1 end         class C; def g = 1 end
  #   C.singleton_class.prepend(M)          class C; class << self; prepend M; end; end
  class ClassCallPass < Pass
    include MethodTable

    MIXES = %i[include prepend extend].freeze
    TABLES = %i[undef_method remove_method private_class_method public_class_method].freeze
    EVALS = %i[class_eval module_eval class_exec module_exec].freeze

    private

    def plan
      @root.statements.body.each { |s| statement(s) if s.is_a?(Prism::CallNode) }
    end

    def statement(s)
      call, name, as = s, s.name, arguments(s)
      if %i[send public_send __send__].include?(name) && as[0].is_a?(Prism::SymbolNode)
        name = as[0].unescaped.to_sym
        as = as.drop(1)
      end
      return if s.safe_navigation? || heredocs_in?(s)

      single = call.receiver.is_a?(Prism::CallNode) && call.receiver.name == :singleton_class && call.receiver.arguments.nil?
      recv = single ? call.receiver.receiver : call.receiver
      return unless recv.is_a?(Prism::ConstantReadNode) && (kind = kind_of(recv.name))
      # 前に定義してあるか
      return if spaces[recv.name] && spaces[recv.name][0].location.start_offset > s.location.start_offset
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == name }

      body = if MIXES.include?(name) then s.block.nil? && mix(name, as)
             elsif TABLES.include?(name) then s.block.nil? && names_of(as) && "#{name} #{as.map(&:slice).join(", ")}"
             elsif EVALS.include?(name) then as.empty? && evaluated(s.block, recv.name)
             end
      return unless body

      body = "class << self; #{body}; end" if single
      @edits[s] = -> { "#{kind} #{recv.name}; #{body}; end" }
    end

    # `include M` の M は、このファイルのトップレベルのモジュール
    def mix(name, as)
      return nil unless as.any? && as.all? { |a| a.is_a?(Prism::ConstantReadNode) && (spaces[a.name]&.first.is_a?(Prism::ModuleNode) || %i[Comparable Enumerable].include?(a.name)) }

      "#{name} #{as.map(&:slice).join(", ")}"
    end

    # ブロックの中では、定数はブロックを書いたところから探し、外の変数が見える。どちらも使わない本体だけ
    def evaluated(b, name)
      return nil unless b.is_a?(Prism::BlockNode) && b.parameters.nil? && b.locals.empty? && b.body.is_a?(Prism::StatementsNode)

      inside = descendants(b.body)
      return nil if inside.any? { |n| n.class.name.match?(/::Constant\w*(?:Write|Target)Node\z/) || space?(n) || (n.is_a?(Prism::NextNode) && enclosing(n, Prism::BlockNode, Prism::DefNode).equal?(b)) || outer_local?(n, b) }
      return nil if inside.any? { |n| n.is_a?(Prism::ConstantReadNode) && own_constant?(name, n.name) }

      from, to = b.body.location.start_offset, b.body.location.end_offset
      @src.byteslice(b.opening_loc.end_offset, from - b.opening_loc.end_offset).then { |gap| "#{"\n" * gap.count("\n")}#{render(from, to, [b.body])}" }
    end

    def outer_local?(n, b)
      return false unless n.class.name.include?("::LocalVariable") && n.respond_to?(:depth)

      up = enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode)
      n.depth.times { up = up.is_a?(Prism::DefNode) || up.nil? ? up : enclosing(up, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ProgramNode) }
      up.nil? || up.is_a?(Prism::ProgramNode) || (!up.equal?(b) && up.location.start_offset < b.location.start_offset)
    end

    # name の中から K と書くと、トップレベルの K でないものが見つかりうるか
    def own_constant?(name, const)
      return Object.const_get(name).const_defined?(const, false) && Object.const_get(name) != Object if spaces[name].nil? && CORE_NAMES.include?(name)

      @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ConstantWriteNode) || space?(n)) && n.name == const && !enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? }
    end
  end

  # `undef f` を、NoMethodError を出す `def f` に、`remove_method :f` を、前の `def f` を消す形に書き換える。
  #
  #   class C; undef f; end                 class C; def f(*) = raise(NoMethodError, "undefined method 'f' for an instance of C"); end
  class UndefPass < Pass
    include MethodTable
    include CoreFacts

    # 組み込みのクラスのうち、値の表示がクラスの名前でないもの
    SINGLE = { NilClass: "nil", TrueClass: "true", FalseClass: "false" }.freeze
    # 組み込みのメソッドが、定義があるかを尋ねずに呼ぶ名前と、組み込みのメソッドは呼ばない名前。取り消した後は、呼ばれると NoMethodError になる
    ALWAYS = %i[== === eql? hash to_s inspect <=> clone dup].freeze
    WIDE = %i[Object Kernel BasicObject Comparable Enumerable Module Class].freeze

    Removal = Struct.new(:stmt, :space, :singleton, :names, :undef)

    private

    def plan
      @removals = removals = @nodes.filter_map { |n| removal(n) }
      return if removals.empty? || code.match?(SHOWN) || error_parts_read?(added: false) || helpers_redefined?
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { HOOK_DEFS.include?(_1.name) }

      @dead = []
      removals.each { |r| rewrite(r) }
      answers
    rescue GiveUp
      @edits.clear
    end

    def removal(n)
      names = if n.is_a?(Prism::UndefNode) then names_of(n.names)
              elsif n.is_a?(Prism::CallNode) && %i[undef_method remove_method].include?(n.name) && n.receiver.nil? && n.block.nil? then names_of(arguments(n))
              else return nil
              end
      up = @parent[@parent[n]]
      singleton = up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode)
      up = @parent[@parent[up]] if singleton
      raise GiveUp unless names && @parent[n].is_a?(Prism::StatementsNode)
      raise GiveUp unless up.is_a?(Prism::ProgramNode) || (space?(up) && top?(up) && spaces[up.name] && up.constant_path.is_a?(Prism::ConstantReadNode))

      Removal.new(n, up, singleton, names, n.is_a?(Prism::UndefNode) || n.name == :undef_method)
    end

    def rewrite(r)
      texts = (@texts ||= {}.compare_by_identity)[r.stmt] = {}
      r.names.each { |m| texts[m] = r.space.is_a?(Prism::ProgramNode) ? top(r, m) : member(r, m) }
      @edits[r.stmt] = -> { texts.values.compact.join("; ").b + blank(r.stmt) }
    end

    # トップレベルの def を取り消した後の呼び出しは、self が main のところからだけ
    def top(r, m)
      raise GiveUp unless r.undef && !BUILTIN[m]
      raise GiveUp unless @nodes.grep(Prism::DefNode).any? { |d| d.name == m && @parent[@parent[d]].equal?(@root) && before?(d, r.stmt) }
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == m && (n.variable_call? || n.receiver || enclosing(n, Prism::ClassNode, Prism::ModuleNode)) } || named?(m)

      "def #{m}(*); raise NoMethodError, \"undefined method '#{m}' for main\"; end"
    end

    # 上のクラスのものが見えるようになっても、書いた def と呼ばれ方の変わらない変換のメソッド
    SHOWING_ABOVE = %i[to_proc to_hash to_str to_ary to_int to_a to_h to_path deconstruct].freeze

    def member(r, m)
      return nil if last_use?(r, m)
      raise GiveUp unless r.undef && ALWAYS.include?(m) && !CORE_NAMES.include?(r.space.name) || m.match?(/\A[a-z_]\w*[?!=]?\z/) && (!UNWRITTEN.include?(m) || m == :each || !r.undef && !r.singleton && SHOWING_ABOVE.include?(m) && ups(r.space.name).any? { |k| (spaces[k] || []).any? { |c| before?(c, r.stmt) && body_of(c).any? { |d| defines?(d, m) } } })
      raise GiveUp if hidden_after?(r) || @nodes.grep(Prism::CallNode).any? { |n| n.name == m && n.variable_call? && (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)) && !apart?(c, r.space) }

      own = definitions(r, m)
      above = above?(r, m)
      return removed(r, m, own, above) unless r.undef

      raise GiveUp if own.empty? && !above || gone_already?(r, m, own)
      own.each { |d| @edits[d] = -> { blank(d) } } if replaceable?(r, m, own)
      gone(r, m)
    end

    # 後に、このファイルのメソッドを動かす文がない `undef` か。名前がなければ起きる NameError は、同じクラスに def があれば起きない
    def last_use?(r, m)
      top = r.singleton ? nil : tops.index { |s| s.equal?(r.space) }
      return false if top.nil?
      return false if definitions(r, m).empty? || @dead.any? { |_, x| x == m } || code.match?(/\b(?:at_exit|END|Thread|Fiber|ObjectSpace|TracePoint|finalizer|method_undefined|method_removed)\b/n)
      return false if @nodes.any? { |n| before?(r.stmt, n) && !n.location.start_offset.between?(r.stmt.location.start_offset, r.stmt.location.end_offset) && (alias_of?(n, m) || marks?(n, m) || removal(n)&.names&.include?(m)) }

      body_of(r.space).drop_while { !_1.equal?(r.stmt) }.drop(1).all? { quiet?(_1) } && tops[top + 1..].all? { |s| quiet?(s) || s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[puts p print].include?(s.name) && s.block.nil? && !method_names.include?(s.name) && arguments(s).all? { constant?(_1) } }
    end

    # クラス c の中の self が、クラス k（か、その下のクラス）の値になりえないか
    def apart?(c, k)
      return false unless [c, k].all? { |x| x.is_a?(Prism::ClassNode) && spaces[x.name]&.any? { _1.equal?(x) } } && c.name != k.name

      !ups(c.name).include?(k.name) && !ups(k.name).include?(c.name)
    end

    # 同じクラスか上のクラスで、もう取り消してあるか。もう一度取り消すと NameError
    def gone_already?(r, m, own)
      @dead.any? { |d, x| x == m && [r.space.name, *ups(r.space.name)].include?(d.space.name) && own.none? { before?(d.stmt, _1) } }
    end

    def marks?(n, m) = n.is_a?(Prism::CallNode) && %i[private protected public private_class_method public_class_method module_function].include?(n.name) && arguments(n).any? { |a| a.respond_to?(:unescaped) && a.unescaped == m.to_s }

    # 取り消す def を、文面から消してよいか
    def replaceable?(r, m, own) = own.all? { |d| d.is_a?(Prism::DefNode) && enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(r.space) } && quiet_between?(r) && @nodes.none? { alias_of?(_1, m) }

    def gone(r, m)
      name = r.space.name
      raise GiveUp if WIDE.include?(name) || (r.singleton && (spaces[name].nil? || busy_class_name?))
      # main や1つの値が extend したもの
      raise GiveUp if r.space.is_a?(Prism::ModuleNode) && @nodes.grep(Prism::CallNode).any? { |n| n.name == :extend && arguments(n).any? && !enclosing(n, Prism::ClassNode, Prism::ModuleNode) }
      # 取り消した名前の alias や `private :f` は NameError
      raise GiveUp if @nodes.any? { |n| before?(r.stmt, n) && (alias_of?(n, m) || marks?(n, m)) }
      # 上に取り消したメソッドがあるときの super は、メッセージが変わる
      raise GiveUp if @nodes.of(Prism::SuperNode, Prism::ForwardingSuperNode).any? { |n| (n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode)) && enclosing(n, Prism::DefNode)&.name == m }

      # トップレベルの同じ名前の def があると、ast_private.rb が、足した例外の文を `private method 'm' called for …` に直してしまう
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == m && d.receiver.nil? && @parent[@parent[d]].equal?(@root) }

      @dead << [r, m]
      who = if r.singleton then "#{r.space.is_a?(Prism::ClassNode) ? "class" : "module"} \#{#{shown("self.name")}}"
            else SINGLE[name] || "an instance of \#{#{shown("self.class")}}"
            end
      "def #{m}(*); raise NoMethodError, \"undefined method '#{m}' for #{who}\"; end"
    end

    # `remove_method :f` の後は、上のクラスの f が見える。前の def が同じ本体にあって、間に何も動かなければ、def を消すだけでよい
    def removed(r, m, own, above)
      raise GiveUp if own.empty? || !own.all?(Prism::DefNode) || CORE_NAMES.include?(r.space.name) || @nodes.any? { alias_of?(_1, m) }

      earlier = earlier_removals(r, m)
      # 定義がもうなければ NameError
      raise GiveUp if earlier.any? { |e| own.none? { |d| before?(e.stmt, d) } }

      undone = earlier.select(&:undef)
      same = [*own, *undone.map(&:stmt)].all? { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(r.space) } && quiet_between?(r)
      raise GiveUp if !same && above && r.singleton
      # 前の `undef` は、後の def と一緒に取り消される
      if same
        undone.each { |e| @texts[e.stmt].delete(m) }
        @dead.reject! { |e, x| x == m && undone.any? { _1.equal?(e) } }
      end
      own.each { |d| @edits[d] = -> { blank(d) } } if same
      return gone(r, m) unless above
      return nil if same
      raise GiveUp unless reached?(r, m)
      return "def #{m} = super()" if SHOWING_ABOVE.include?(m)

      "def #{m}(*#{PREFIX}r, &#{PREFIX}b); super(*#{PREFIX}r, &#{PREFIX}b); end"
    end

    # 取り消した所で、もう `super` が m に届くか。届かない `super` は、NoMethodError の文が「メソッドがない」ものと違う。
    # prepend したモジュールと、後で混ぜるモジュールのものには届かない
    def reached?(r, m)
      Object.method_defined?(m) || ups_by(r.stmt, r.space.name, %i[include]).any? do |k|
        spaces[k] ? spaces[k].flat_map { body_of(_1) }.any? { |s| before?(s, r.stmt) && !(s.is_a?(Prism::DefNode) && s.receiver) && defines?(s, m) } : Object.const_defined?(k) && Object.const_get(k).method_defined?(m)
      end
    end

    # 文 stmt までに name の上にあるクラスと、mixes で混ぜたモジュールの名前。その上のものには prepend したモジュールも入る
    def ups_by(stmt, name, mixes, seen = [])
      return [] if seen.include?(name)

      near = (spaces[name] || []).select { |c| before?(c, stmt) }.flat_map do |c|
        mixed = body_of(c).select { |s| s.is_a?(Prism::CallNode) && mixes.include?(s.name) && s.receiver.nil? && before?(s, stmt) }.flat_map { |s| arguments(s) }
        [*mixed, *(c.superclass if c.is_a?(Prism::ClassNode))].map { |x| x.is_a?(Prism::ConstantReadNode) ? x.name : raise(GiveUp) }
      end
      near + near.flat_map { |k| ups_by(stmt, k, %i[include prepend], seen + [name]) }
    end

    # 同じクラスの m を取り消した、r より前の `undef` と `remove_method`
    def earlier_removals(r, m) = @removals.select { |e| e.space.respond_to?(:name) && e.space.name == r.space.name && e.singleton == r.singleton && e.names.include?(m) && before?(e.stmt, r.stmt) }

    def quiet_between?(r) = body_of(r.space).take_while { _1.location.start_offset < r.stmt.location.start_offset }.all? { quiet?(_1) }

    def alias_of?(n, m)
      old = n.is_a?(Prism::AliasMethodNode) ? n.old_name : (n.is_a?(Prism::CallNode) && n.name == :alias_method ? arguments(n)[1] : nil)
      old.respond_to?(:unescaped) && old.unescaped == m.to_s
    end

    def before?(a, b) = a.location.start_offset < b.location.start_offset

    # 取り消す前に、同じクラスに書いた m の定義（def か attr_*）
    def definitions(r, m)
      (spaces[r.space.name] || []).flat_map { |c| body_of(c) }.flat_map { |s| s.is_a?(Prism::SingletonClassNode) ? body_of(s).map { [_1, true] } : [[s, s.is_a?(Prism::DefNode) && !s.receiver.nil?]] }
                                  .select { |s, single| single == r.singleton && before?(s, r.stmt) && defines?(s, m) }.map(&:first)
    end

    def defines?(s, m)
      case s
      when Prism::DefNode then s.name == m
      when Prism::AliasMethodNode then s.new_name.respond_to?(:unescaped) && s.new_name.unescaped == m.to_s
      when Prism::CallNode
        as = arguments(s)
        return as[0].respond_to?(:unescaped) && as[0].unescaped == m.to_s if s.name == :alias_method

        made = { attr_reader: [""], attr_accessor: ["", "="], attr_writer: ["="] }[s.name] || []
        as.any? { |a| a.respond_to?(:unescaped) && made.any? { a.unescaped + _1 == m.to_s } }
      end
    end

    # 上のクラスか、include したモジュールか、組み込みのクラスが m を持つか
    def above?(r, m)
      return r.singleton ? Class.method_defined?(m) || single_above?(r.space, m) : Object.const_get(r.space.name).method_defined?(m) if CORE_NAMES.include?(r.space.name)

      ups(r.space.name).any? do |k|
        if spaces[k] then spaces[k].flat_map { body_of(_1) }.any? { |s| !r.singleton && !(s.is_a?(Prism::DefNode) && s.receiver) && defines?(s, m) || (r.singleton && s.is_a?(Prism::DefNode) && s.receiver && s.name == m) }
        else Object.const_defined?(k) && (r.singleton ? Object.const_get(k).respond_to?(m) : Object.const_get(k).method_defined?(m))
        end
      end || (r.singleton ? Class.method_defined?(m) : Object.method_defined?(m) && !r.space.is_a?(Prism::ModuleNode))
    end

    def single_above?(space, m) = Object.const_get(space.name).respond_to?(m)

    # `private` の後に置くと、取り消したメソッドの呼び出しのメッセージが変わる
    def hidden_after?(r)
      @parent[r.stmt].body.any? { |s| before?(s, r.stmt) && s.is_a?(Prism::CallNode) && %i[private protected module_function].include?(s.name) && s.receiver.nil? && s.arguments.nil? }
    end

    # 名前の値から m を呼ぶか、聞くか
    def named?(m) = @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == m.to_s && !@parent[n].is_a?(Prism::UndefNode) }

    # `x.respond_to?(:f)` は、f を取り消したクラスの値なら false
    def answers
      asks = @nodes.grep(Prism::CallNode).select { |n| n.name == :respond_to? }
      return if asks.empty?

      asks.each do |n|
        as = arguments(n)
        raise GiveUp unless as.size == 1 && names_of(as)

        m = names_of(as)[0]
        dead = @dead.select { |_, x| x == m }
        next if dead.empty?

        # 取り消す前に聞くと true、後で定義し直せば true。取り消した後にだけ聞き、後に定義もないときだけ
        raise GiveUp unless n.receiver && dead.all? { |r, _| !CORE_NAMES.include?(r.space.name) && !r.singleton && r.space.is_a?(Prism::ClassNode) && (loud_before(top_index(r.stmt)).empty? && quiet_between?(r) || before?(r.stmt, n) && enclosing(n, Prism::DefNode).nil?) }
        raise GiveUp if @nodes.any? { |d| defines?(d, m) && dead.any? { |r, _| before?(r.stmt, d) || !@edits[d] && below?(d, r.space.name) } }

        # prepend したモジュールや、継承したクラスが include したモジュールにある
        raise GiveUp if @nodes.any? { |d| defines?(d, m) && enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode) }

        t = temp
        @edits[n] = -> { "((#{t} = #{text(n.receiver)}).is_a?(#{dead.map { |r, _| r.space.name }.uniq.join(") || #{t}.is_a?(")}) ? false : #{t}.respond_to?(#{as[0].slice}))" }
      end
    end

    # d が name を継承するクラスの定義か
    def below?(d, name)
      c = enclosing(d, Prism::ClassNode)
      c && c.name != name && spaces[c.name] && ups(c.name).include?(name)
    end
  end

  # `prepend M` を、継承に書き換える。元の定義を上のクラスに移し、その下に、M のメソッドを写したクラスを挟む。
  #
  #   class C < P                           class C__sr_own < P
  #     prepend M
  #     def f = 1                             def f = 1
  #   end                                   end; class C__sr_layer1 < C__sr_own; include M; def f = super + 1; end; class C < C__sr_layer1; end
  #
  # C のメソッドを探す順は、どちらも M、元の C、P になる。C を開き直して後から prepend するときも、挟むクラスは初めから置いて、prepend するところで
  # 中身を足すので、間に動く文から見えるものは同じになる。写したメソッドの `super` は、クラスの継承の `super` になる。
  # 組み込みのクラスには上のクラスを足せないので、M のメソッドを直接書く（`super` は、CorePass が元のメソッドの呼び出しに直す）。
  class PrependPass < Pass
    include MethodTable
    include OneLine

    OWN = "#{PREFIX}own"
    LAYER = "#{PREFIX}layer"

    Prepend = Struct.new(:stmt, :space, :singleton, :mods)

    private

    def plan
      @all = @nodes.grep(Prism::CallNode).filter_map { |n| prepended(n) }
      return if @all.empty? || code.match?(SHOWN) || code.match?(/\b(?:constants|const_get|const_defined\?)/n)
      # `singleton_class.prepend(M)` のように、読めない形の prepend が残るもの
      raise GiveUp if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && n.name == :prepend) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "prepend") }
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :prepend && @all.none? { |p| p.stmt.equal?(n) } && arguments(n).any? { |a| a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::ConstantPathNode) } }

      # prepend したモジュールが Enumerable などを include していると、クラスに書いたものより、そのメソッドが先に見つかる
      raise GiveUp if @all.any? { |p| !p.singleton && shadowed?(p) }

      hooks
      @tails = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      @moved = {}.compare_by_identity
      @all.group_by { _1.space.name }.each { |name, ps| CORE_NAMES.include?(name) ? core(name, ps) : own(name, ps) }
      hide_modules
      @tails.each { |n, texts| @edits[n] = -> { ([@moved[n]&.call || inner(n)] + texts.map(&:call)).join("; ".b) } }
    rescue GiveUp
      @edits.clear
    end

    def shadowed?(p)
      ups = p.mods.flat_map { |m| ups(m) } & %i[Enumerable Comparable]
      (spaces[p.space.name] || []).flat_map { |c| body_of(c) }.grep(Prism::DefNode).any? { |d| d.receiver.nil? && ups.any? { |k| Object.const_get(k).method_defined?(d.name) } }
    end

    def prepended(n)
      return nil unless n.is_a?(Prism::CallNode) && n.name == :prepend && (n.receiver.nil? || n.receiver.is_a?(Prism::ConstantReadNode))

      up = @parent[@parent[n]]
      singleton = up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode)
      up = @parent[@parent[up]] if singleton
      as = arguments(n)
      raise GiveUp unless n.receiver.nil? && n.block.nil? && @parent[n].is_a?(Prism::StatementsNode) && space?(up) && top?(up) && (spaces[up.name] || []).include?(up)
      raise GiveUp unless as.any? && as.all? { |a| a.is_a?(Prism::ConstantReadNode) && spaces[a.name]&.first.is_a?(Prism::ModuleNode) }
      raise GiveUp unless as.all? { |a| spaces[a.name][0].location.end_offset < n.location.start_offset }

      Prepend.new(n, up, singleton, as.reverse.map(&:name))
    end

    # `def self.prepended(base)` は、prepend だけされるモジュールなら `def self.included(base)` と同じ時点で動く
    def hooks
      found = @nodes.grep(Prism::DefNode).select { HOOK_DEFS.include?(_1.name) }
      return if found.empty?

      found.each do |d|
        up = @parent[@parent[d]]
        next if %i[included extended].include?(d.name) && up.is_a?(Prism::ModuleNode) && @all.none? { _1.mods.include?(up.name) }
        raise GiveUp unless d.name == :prepended && d.receiver.is_a?(Prism::SelfNode) && up.is_a?(Prism::ModuleNode) && !mixed_in?(up.name) && @all.none? { |p| p.singleton && p.mods.include?(up.name) }
        # 元の定義は、もう全部すんでいる。フックがそれを見ないこと
        raise GiveUp unless descendants(d).grep(Prism::CallNode).all? { |c| %i[puts print p extend include attr_reader attr_accessor name to_s inspect class_eval << +].include?(c.name) } || @all.select { _1.mods.include?(up.name) }.all? { |p| body_of(p.space).last.equal?(p.stmt) }
        raise GiveUp if descendants(d).any? { |s| s.is_a?(Prism::ForwardingSuperNode) || s.is_a?(Prism::SuperNode) }

        at = d.name_loc.start_offset
        @edits[d] = -> { @src.byteslice(d.location.start_offset, at - d.location.start_offset) + "included" + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) }
      end
    end

    # モジュール m を、include か extend するところがあるか
    def mixed_in?(m)
      @nodes.grep(Prism::CallNode).any? { |n| %i[include extend].include?(n.name) && arguments(n).any? { |a| a.respond_to?(:name) && a.name == m } }
    end

    def own(name, ps)
      nodes = spaces[name]
      raise GiveUp unless nodes.all?(Prism::ClassNode) && nodes.all? { _1.body.nil? || _1.body.is_a?(Prism::StatementsNode) }
      raise GiveUp unless nodes.all? { |c| body_of(c).all? { |s| declares?(s) } }
      # `C = Struct.new(…)` を開き直したもの
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == name }

      mods = ps.flat_map(&:mods)
      raise GiveUp if mods.uniq.size != mods.size || mods.any? { |m| mixed_elsewhere?(m, ps) || later_module?(m, ps) }
      shifted!(nodes, ps, mods)
      own_constants(name, nodes)
      ps.each { |p| @edits[p.stmt] = -> { blank(p.stmt) } }
      layers = mods.each_index.map { |i| "#{name}#{LAYER}#{i + 1}" }
      nodes.each_with_index do |c, i|
        @moved[c] = -> { moved(c, name) }
        @tails[c]
        # 初めの定義の後に、空のクラスを並べる
        @tails[c] << -> { ["#{name}#{OWN}", *layers, name].each_cons(2).map { |up, k| "class #{k} < #{up}; end" }.join("; ") } if i.zero?
        ps.select { _1.space.equal?(c) }.each do |p|
          p.mods.each { |m| @tails[c] << (t = layer(layers[mods.index(m)], m, p) and -> { t }) }
        end
      end
      # prepend の後に M を開き直して足すメソッド
      ps.each do |p|
        p.mods.each do |m|
          spaces[m].select { _1.location.start_offset > p.stmt.location.start_offset }.each { |c| t = copied(layers[mods.index(m)], c, p.singleton); @tails[c] << -> { t } }
        end
      end
    end

    # 元の定義を上のクラスに移すと変わるもの: M の定数、prepend の後の alias（M のメソッドを指す）、include したモジュールのフックに渡るクラス
    def shifted!(nodes, ps, mods)
      raise GiveUp if mods.any? { |m| spaces[m].any? { |c| body_of(c).any? { |s| s.is_a?(Prism::ConstantWriteNode) || space?(s) } } } && nodes.any? { |c| descendants(c).any?(Prism::ConstantReadNode) }
      raise GiveUp if nodes.flat_map { body_of(_1) }.any? { |s| (s.is_a?(Prism::AliasMethodNode) || (s.is_a?(Prism::CallNode) && s.name == :alias_method)) && ps.any? { |p| p.stmt.location.start_offset < s.location.start_offset } }

      mixed = nodes.flat_map { body_of(_1) }.select { |s| s.is_a?(Prism::CallNode) && %i[include extend].include?(s.name) }.flat_map { arguments(_1) }
      raise GiveUp if mixed.any? { |a| a.is_a?(Prism::ConstantReadNode) && spaces[a.name]&.any? { |c| body_of(c).any? { |d| d.is_a?(Prism::DefNode) && HOOK_DEFS.include?(d.name) } } }
    end

    def moved(c, name)
      at = c.constant_path.location
      from = c.location.start_offset
      @src.byteslice(from, at.start_offset - from) + "#{name}#{OWN}".b + render(at.end_offset, c.location.end_offset, c.compact_child_nodes)
    end

    # モジュール m を挟むクラス k の中身
    def layer(k, m, p)
      texts = spaces[m].select { _1.location.start_offset < p.stmt.location.start_offset }.map { |c| copied(k, c, p.singleton) }
      mix = "class #{k}; include #{m}; end" if (shown = !p.singleton && shown_module?(m))
      # 写したメソッドの super は、include した M の同じメソッドに行ってしまう
      raise GiveUp if shown && spaces[m].any? { |c| descendants(c).any? { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) } }

      # include のフックは、C を開く形で動かす
      mix = "class #{p.space.name}; include #{m}; end" if hooked?(m)
      [*texts, *mix].join("; ".b)
    end

    def hooked?(m) = spaces[m].any? { |c| body_of(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :prepended } }

    # モジュール m を、`x.is_a?(m)` などの値として使うか
    def shown_module?(m)
      @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == m && !space?(@parent[n]) && !@parent[n].is_a?(Prism::ConstantPathNode) && @all.none? { |p| arguments(p.stmt).any? { |a| a.equal?(n) } } }
    end

    # モジュールの本体 c のメソッドを、クラス k に写す
    def copied(k, c, singleton)
      stmts = body_of(c).reject { |s| s.is_a?(Prism::ConstantWriteNode) || (s.is_a?(Prism::DefNode) && s.receiver) || s.is_a?(Prism::SingletonClassNode) }
      raise GiveUp unless stmts.all? { |s| s.is_a?(Prism::DefNode) || (!singleton && copyable?(s)) }
      raise GiveUp if singleton && stmts.any? { |s| descendants(s).any? { |n| n.is_a?(Prism::SuperNode) && n.block || n.class.name.include?("::InstanceVariable") } }

      texts = stmts.map { |s| lexical(s, one_line(s, singleton:) || raise(GiveUp), c.name) }
      "class #{k}; ".b + texts.join("; ") + "; end".b
    end

    def copyable?(s)
      s.is_a?(Prism::AliasMethodNode) ||
        (s.is_a?(Prism::CallNode) && s.receiver.nil? && s.block.nil? && %i[attr_reader attr_writer attr_accessor include private public protected alias_method].include?(s.name) &&
          arguments(s).all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::DefNode) })
    end

    # 写したメソッドの中では、モジュール m の定数が名前だけで見えない
    def lexical(node, line, m)
      consts = @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ConstantWriteNode) || space?(n)) && enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name == m }.map(&:name)
      raise GiveUp if descendants(node).any? { |n| n.is_a?(Prism::ClassVariableReadNode) || n.is_a?(Prism::ClassVariableWriteNode) || (n.is_a?(Prism::DefNode) && !n.equal?(node) && !@parent[@parent[n]].equal?(node)) }
      return line if consts.empty?

      tree = Prism.parse(line.dup.force_encoding(@enc)).value
      found = []
      stack = [[tree, nil]]
      while (n, up = stack.pop)
        found << n if n.is_a?(Prism::ConstantReadNode) && consts.include?(n.name)
        raise GiveUp if n.is_a?(Prism::ConstantPathNode) && n.parent.nil?
        n.compact_child_nodes.each { stack << [_1, n] }
      end
      found.sort_by { -_1.location.start_offset }.each { |n| line = line.dup.tap { |x| x.insert(n.location.start_offset, "#{m}::") } }
      line
    end

    # `C::K` は、移した先の C__sr_own::K
    def own_constants(name, nodes)
      consts = nodes.flat_map { body_of(_1) }.grep(Prism::ConstantWriteNode).map(&:name)
      @nodes.grep(Prism::ConstantPathNode).each do |n|
        next unless n.is_a?(Prism::ConstantPathNode) && n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == name && consts.include?(n.name)

        @edits[n.parent] = -> { "#{name}#{OWN}" }
      end
    end

    # 写した後のモジュールのメソッドは、ほかに使うところがなければ消す（モジュールの中の `super` は、そのままでは読めない）
    def hide_modules
      @all.flat_map(&:mods).uniq.each do |m|
        next if mixed_in?(m)

        spaces[m].each { |c| body_of(c).each { |s| @edits[s] = -> { blank(s) } unless s.is_a?(Prism::ConstantWriteNode) || (s.is_a?(Prism::DefNode) && s.receiver) || s.is_a?(Prism::SingletonClassNode) } }
      end
    end

    # M が、間に別の `class C` のある形で開き直されていても、prepend より前の分は写してある。写すのは1つのクラスにだけ
    def later_module?(m, ps) = @all.count { |p| p.mods.include?(m) && p.space.name == ps[0].space.name } > 1

    # 本体の文が、self がどのクラスでも同じ宣言か
    def declares?(s)
      case s
      when Prism::DefNode then s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)
      when Prism::AliasMethodNode then true
      when Prism::ConstantWriteNode then constant?(s.value)
      when Prism::ClassVariableWriteNode then constant?(s.value)
      when Prism::SingletonClassNode then s.expression.is_a?(Prism::SelfNode) && body_of(s).all? { |x| !x.is_a?(Prism::ConstantWriteNode) && declares?(x) }
      when Prism::CallNode
        s.receiver.nil? && s.block.nil? && %i[attr_reader attr_writer attr_accessor private public protected include extend prepend alias_method private_class_method].include?(s.name) &&
          arguments(s).all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::ConstantReadNode) || (a.is_a?(Prism::DefNode) && declares?(a)) }
      else false
      end
    end

    # m が、並びの中のほかのクラスにも混ぜられていて、`prepend M` が何もしないか、並びが変わりうるか
    def mixed_elsewhere?(m, ps)
      @nodes.grep(Prism::CallNode).any? do |n|
        %i[include extend prepend].include?(n.name) && ps.none? { _1.stmt.equal?(n) } && arguments(n).any? { |a| a.respond_to?(:name) && a.name == m } &&
          related?(enclosing(n, Prism::ClassNode, Prism::ModuleNode), ps[0].space.name)
      end
    end

    def related?(c, name)
      return true if c.nil? || c.is_a?(Prism::ModuleNode) || c.name == name

      chain(name).include?(c.name) || chain(c.name).include?(name)
    end

    def chain(name, seen = [])
      s = spaces[name]&.first
      up = s.superclass if s.is_a?(Prism::ClassNode)
      up.is_a?(Prism::ConstantReadNode) && !seen.include?(up.name) ? [up.name, *chain(up.name, seen + [name])] : []
    end

    # 組み込みのクラス a と b の、片方がもう片方を継承するか取り込んでいるか
    def akin?(a, b) = !Object.const_defined?(a) || !Object.const_defined?(b) || !(Object.const_get(a) <=> Object.const_get(b)).nil?

    # 組み込みのクラス: M の def を並べる。M を値としても使うなら、祖先の並びが見えるので扱わない
    def core(name, ps)
      mods = ps.flat_map(&:mods)
      raise GiveUp if ps.any?(&:singleton) || @nodes.grep(Prism::DefNode).any? { |n| HOOK_DEFS.include?(n.name) && (!%i[included extended inherited prepended].include?(n.name) || mods.include?(@parent[@parent[n]].then { |c| space?(c) ? c.name : nil })) }
      defs = mods.flat_map { |m| spaces[m].flat_map { body_of(_1) } }
      raise GiveUp unless defs.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? }
      opened = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| space?(n) && CORE_NAMES.include?(n.name) && akin?(n.name, name) }.flat_map { body_of(_1) }.grep(Prism::DefNode)
      raise GiveUp if (defs + opened).map(&:name).tally.any? { |_, k| k > 1 }
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| mods.include?(n.name) && !space?(@parent[n]) && @all.none? { |p| p.space.name == name && arguments(p.stmt).include?(n) } }
      raise GiveUp if mods.any? { |m| spaces[m].any? { |c| c.location.start_offset > ps[0].stmt.location.start_offset } }

      ps.each do |p|
        lines = p.mods.flat_map { |m| spaces[m].flat_map { |c| body_of(c).map { |d| over(d, lexical(d, one_line(d) || raise(GiveUp), m)) } } }
        @edits[p.stmt] = -> { lines.join("; ") + blank(p.stmt) }
      end
    end

    # 組み込みのメソッドに重ねる def。`super` は、元のメソッドにつけた別名の呼び出しにする
    #
    #   def size = super + 1        alias __sr_own_size size; def size = __sr_own_size() + 1
    def over(d, line)
      return line if descendants(d).none? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) }
      raise GiveUp unless d.name.match?(/\A[a-z_]\w*[?!]?\z/)

      old = "#{PREFIX}own_#{d.name}"
      tree = Prism.parse(line.dup.force_encoding(@enc)).value.statements.body[0]
      # 呼び出しにブロックがあれば、書いていない super も引き継ぐ
      passes = @nodes.grep(Prism::CallNode).any? { |n| n.name == d.name && n.block }
      own = tree.parameters&.block
      raise GiveUp if own ? own.name.nil? : passes && descendants(tree).any?(Prism::YieldNode)
      block = own ? "&#{own.name}" : ("&#{PREFIX}b" if passes)

      cuts = descendants(tree).filter_map do |n|
        case n
        when Prism::ForwardingSuperNode
          raise GiveUp if n.block
          [n.location.start_offset, 5, "#{old}(#{[*forwarded(tree.parameters), *block].join(", ")})"]
        when Prism::SuperNode
          raise GiveUp if block && n.block.nil?
          [n.keyword_loc.start_offset, 5, old]
        end
      end
      out = line.dup
      cuts.sort_by { -_1[0] }.each { |at, len, new| out[at, len] = new.b }
      if passes && !own
        at = tree.rparen_loc&.start_offset
        if at then out.insert(at, "#{", " if tree.parameters}&#{PREFIX}b")
        else raise GiveUp if tree.parameters
             out.insert(tree.name_loc.end_offset, "(&#{PREFIX}b)")
        end
      end
      "alias #{old} #{d.name}; ".b + out
    end

    # 引数を書かない `super` が渡すもの
    def forwarded(ps)
      return [] if ps.nil?
      raise GiveUp if ps.posts.any? || ps.keywords.any? || ps.keyword_rest || (ps.rest && ps.rest.name.nil?) || !ps.requireds.all?(Prism::RequiredParameterNode)

      (ps.requireds + ps.optionals).map { _1.name.to_s } + (ps.rest ? ["*#{ps.rest.name}"] : [])
    end
  end
end
