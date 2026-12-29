# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # トップレベルの def のうち、組み込みのメソッドと同じ名前のものの、名前を変える
  # （docs/decisions/2026-12-24-dynamic-definitions.md）。harness/ast.rb は、Object が持つ名前と Ruby が中で呼ぶ名前の def を読まない。
  #
  #   def size(v) = v.length + 1       def __sr_top_size(v) = v.length + 1
  #   p size("ab")                     p __sr_top_size("ab")
  class TopNamePass < Pass
    include MethodTable
    include CaughtErrors

    # レシーバなしで呼ぶ Kernel の関数。組み込みのメソッドが中で呼ぶことはない
    FUNCTIONS = %i[raise fail throw puts print putc format sprintf loop warn open test srand rand readline readlines gets lambda proc load sleep system select].freeze
    # Ruby が Object の値に尋ねないか、尋ねるところを下の `asked?` で断る名前
    NAMES = %i[call size integer? succ send each coerce hash itself].freeze
    # Object の値がどれも持つ名前。レシーバのある呼び出しの行き先も変わる
    EVERY = %i[send hash itself].freeze
    HIDDEN = /\b(?:__method__|caller|caller_locations|backtrace|binding|eval|method_missing|respond_to_missing\?|instance_eval|instance_exec|class_eval|module_eval|class_exec|module_exec|methods|private_methods|private_instance_methods|private_method_defined\?|TracePoint|refine|BasicObject)(?!\w)/n

    private

    def plan
      tops = @nodes.grep(Prism::DefNode).select { |n| n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode).nil? && (FUNCTIONS + NAMES).include?(n.name) }
      return if tops.empty? || code.match?(HIDDEN)

      tops.group_by(&:name).each { |m, ds| rename(m, ds) }
    end

    def rename(m, ds)
      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == m }
      bare, sent = calls.partition { |n| n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) }
      return if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| n.unescaped.b == m.to_s.b && naming?(n) }
      return if bare.any? { |n| enclosing(n, Prism::DefinedNode) || n.is_a?(Prism::SuperNode) } || asked?(m, sent)
      return if ds.any? { |d| descendants(d).any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) } }
      return unless own_main?(m, bare, ds) && ready?(ds[0], bare)

      ds.each { |d| @edits[d] = -> { spliced(d, d.name_loc, "#{PREFIX}top_#{m}") } }
      bare.each { |n| @edits[n] = -> { spliced(n, n.message_loc, "#{PREFIX}top_#{m}") } }
    end

    # メソッドの名前を受け取る呼び出し
    NAMERS = %i[send __send__ public_send method public_method singleton_method instance_method public_instance_method respond_to? to_proc inject reduce private public protected module_function
                alias_method undef_method remove_method define_method define_singleton_method attr attr_reader attr_writer attr_accessor private_class_method public_class_method
                private_method_defined? public_method_defined? method_defined? def_delegator def_delegators def_instance_delegator def_instance_delegators to_enum enum_for each_entry].freeze

    # Symbol・文字列 n が、メソッドの名前として使われうるか。名前で呼ぶ書き方のないファイルでは、値にしかならない
    def naming?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::UndefNode) || up.is_a?(Prism::BlockArgumentNode)

      @by_name ||= @nodes.of(Prism::CallNode, Prism::BlockArgumentNode).any? { |c| c.is_a?(Prism::CallNode) ? NAMERS.include?(c.name) : names_method?(c.expression) } ? :yes : :no
      @by_name == :yes
    end

    # `&x` の x が Symbol になりうるか
    def names_method?(e) = !(e.nil? || e.is_a?(Prism::SymbolNode) || e.is_a?(Prism::LambdaNode) || block_parameter?(e))

    # n の文面の、名前 loc のところだけを name にする
    def spliced(n, loc, name)
      from = n.is_a?(Prism::CallNode) ? loc.start_offset : n.location.start_offset
      parts = n.is_a?(Prism::CallNode) ? n.compact_child_nodes - [n.receiver] : n.compact_child_nodes
      @src.byteslice(from, loc.start_offset - from) + name.b + render(loc.end_offset, n.location.end_offset, parts)
    end

    # 名前を変えると、レシーバのある呼び出し sent か、組み込みのメソッドの動きが変わりうるか
    def asked?(m, sent)
      return true if sent.any? && (EVERY.include?(m) || rescues_missing?)

      case m
      when :hash then @nodes.any? { |n| space?(n) || (n.is_a?(Prism::ConstantReadNode) && %i[Object Struct Data].include?(n.name)) }
      # 数の演算子は、右辺の private の coerce も呼ぶ。ないときは TypeError になる
      when :coerce then @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).any? && @nodes.any? { |n| %i[+ - * / % ** <=> < > <= >= == & | ^ div modulo fdiv sum inject reduce].include?(n.respond_to?(:binary_operator) ? n.binary_operator : n.is_a?(Prism::CallNode) && n.name) }
      end
    end

    # レシーバのない呼び出しが、どれもトップレベルの m を呼ぶか。m を持つクラスの中からは、そのクラスの m を呼ぶ
    def own_main?(m, bare, ds)
      return bare.all? { |n| enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode).nil? } if @nodes.grep(Prism::DefNode).any? { |n| n.name == m && !ds.include?(n) }

      inside = bare.any? { |n| enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode) }
      # 組み込みのクラスを継承したり開いたりした中では、組み込みの m が先に見つかる
      !inside || @nodes.none? do |n|
        space?(n) && (CORE_NAMES.include?(n.name) || (n.is_a?(Prism::ClassNode) && n.superclass && !(n.superclass.is_a?(Prism::ConstantReadNode) && (spaces.key?(n.superclass.name) || CORE_ERRORS.include?(n.superclass.name)))))
      end
    end

    # 最初の def が動く前に、m を呼ばないか
    def ready?(d, bare)
      return false unless @parent[@parent[d]].is_a?(Prism::ProgramNode)

      early = bare.select { _1.location.start_offset < d.location.start_offset }
      early.empty? || (early.all? { enclosing(_1, Prism::DefNode) } && defines_only?(d))
    end
  end

  # トップレベルの文が、まだ動いていない `def f` の f を、変数のような書き方で呼ぶとき、起きる NameError を文面に書く
  class EarlyNamePass < Pass
    include MethodTable

    # def の中から変数のように書いて呼ぶ `f` のうち、トップレベルの `def f` より前の文から動きうるもの（`def a = f; a; def f = 1`）
    def self.inside(stmts)
      firsts = stmts.each_with_index.filter_map { |s, i| [s.name, i] if s.is_a?(Prism::DefNode) && s.receiver.nil? && !s.name.start_with?(PREFIX) }.reverse.to_h
      defs = Hash.new { |h, k| h[k] = [] }
      waiting = stmts.first(firsts.values.max || 0)
      # 最後の def までに def しかなければ、どの本体も、def が全部済んでから動く
      return {} if waiting.all?(Prism::DefNode)

      tops = stmts.to_h { |s| [s, true] }.compare_by_identity
      made = {}
      each_node(stmts) do |n|
        defs[n.name] << n if n.is_a?(Prism::DefNode)
        makes(n).each { |k| made[k] = true }
      end
      seen = {}
      out = {}.compare_by_identity
      waiting.each_with_index do |s, i|
        todo = [s]
        while (from = todo.pop)
          named = []
          each_node(from.is_a?(Prism::DefNode) ? [from.parameters, from.body].compact : [from], into_defs: false) do |n|
            named << (n.name == :new ? :initialize : n.name) if n.is_a?(Prism::CallNode)
            named << n.unescaped.to_sym if n.is_a?(Prism::SymbolNode) && n.unescaped&.valid_encoding?
            next unless from.is_a?(Prism::DefNode) && n.is_a?(Prism::CallNode) && n.variable_call? && (firsts[n.name] || 0) > i && defs[n.name].all? { |d| tops.key?(d) } && (tops.key?(from) || !made[n.name]) && !given?(n.name, top: tops.key?(from))

            # 名前のわからないメソッドを作るファイルでは、self が自分の n.name を持つかもしれない
            out[n] = tops.key?(from) || !made.key?(nil) ? true : :unsure
          end
          named.each { |k| defs[k].each { |d| todo << d } unless seen[k] || !defs.key?(k); seen[k] = true }
        end
      end
      out
    end

    # def のほかに、引数の名前のメソッドを作る呼び出し
    DEFINERS = %i[define_method define_singleton_method alias_method attr attr_reader attr_accessor
                  def_delegator def_delegators def_instance_delegator def_instance_delegators].freeze
    EVALS = %i[eval class_eval module_eval instance_eval].freeze

    # def のほかの書き方（`attr_reader :b`・`Struct.new(:b)`・`define_method(:b)`・`alias b c` など）で、n が作るメソッドの名前。
    # 決まらなければ nil（`:*` などの記号は、文字列 "*" にもある）
    def self.makes(n)
      return [n.new_name.is_a?(Prism::SymbolNode) ? n.new_name.unescaped&.to_sym : nil] if n.is_a?(Prism::AliasMethodNode)
      return [] unless n.is_a?(Prism::CallNode)

      args = (n.arguments&.arguments || []).flat_map { |a| a.is_a?(Prism::ArrayNode) ? a.elements : [a] }
      name = n.name
      if %i[send __send__ public_send].include?(name) && !args.empty?
        return [nil] unless (name = literal_name(args.shift))
      end
      return [nil] if EVALS.include?(name) && !args.empty?

      args = args.first(1) if %i[alias_method define_method define_singleton_method].include?(name)
      made = DEFINERS.include?(name) || name == :new && constant_named?(n.receiver, :Struct) || name == :define && constant_named?(n.receiver, :Data)
      made ? args.reject { |a| a.is_a?(Prism::KeywordHashNode) }.map { |a| literal_name(a) } : []
    end

    def self.literal_name(a) = ((a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped&.valid_encoding? ? a.unescaped.to_sym : nil)
    def self.constant_named?(r, name) = (r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)) && r.name == name

    # 組み込みのメソッドが動きうる名前か。main では Object のものだけ
    def self.given?(name, top: true) = top ? Object.method_defined?(name) || Object.private_method_defined?(name) : BUILTIN[name]

    def self.each_node(nodes, into_defs: true)
      todo = nodes.reverse
      while (n = todo.pop)
        yield n
        todo.concat(n.compact_child_nodes.reverse) unless n.is_a?(Prism::DefinedNode) || !into_defs && n.is_a?(Prism::DefNode)
      end
    end

    private

    def plan
      firsts = @root.statements.body.each_with_index.filter_map { |s, i| [s.name, i] if s.is_a?(Prism::DefNode) && s.receiver.nil? }.reverse.to_h
      inside(firsts)
      return if firsts.empty? || error_parts_read? || helpers_redefined? || code.match?(/\b(?:method_missing|define_method|instance_eval|instance_exec|eval|backtrace)\b/n)

      @root.statements.body.each_with_index do |s, i|
        next if s.is_a?(Prism::DefNode)

        descendants(s).each do |n|
          next unless n.is_a?(Prism::CallNode) && (n.variable_call? || n.receiver.nil? && n.block) && (firsts[n.name] || 0) > i && !enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::DefinedNode)
          next if @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name && d.location.start_offset < s.location.end_offset } || self.class.given?(n.name)

          missing = "raise(NameError, \"undefined local variable or method '#{n.name}' for main\")"
          # 引数は、メソッドを探す前に評価する
          missing = "raise(NoMethodError, \"undefined method '#{n.name}' for main\")" unless n.variable_call?
          next if n.block && (heredocs_in?(n) || !arguments(n).all? { |a| constant?(a) || a.is_a?(Prism::LocalVariableReadNode) } || n.block.is_a?(Prism::BlockArgumentNode) && !n.block.expression.is_a?(Prism::LocalVariableReadNode))
          next @edits[n] = -> { missing } unless enclosing(n, Prism::BlockNode, Prism::LambdaNode)

          # ブロックは def の後で動くこともあるので、def が動いたかを見る
          d = @root.statements.body[firsts[n.name]]
          next if rebound?(n) || heredocs_in?(d)

          guard(n, d, missing)
        end
      end
    end

    # def の中からの呼び出し。例外の中身を決められなければ、def より前に動いたところで止める
    def inside(firsts)
      calls = self.class.inside(@root.statements.body)
      return if calls.empty?

      unknown = error_parts_read? || helpers_redefined? || code.match?(/\b(?:method_missing|backtrace)\b/n)
      calls.each do |n, sure|
        d = @root.statements.body[firsts[n.name]]
        stop = "#{PREFIX}out_of_model(\"#{n.name} called before its definition\")"
        next @edits[n] = -> { stop } if heredocs_in?(d)

        guard(n, d, unknown || sure == :unsure ? stop : "raise(NameError, \"undefined local variable or method '#{n.name}' for #{receiver(n)}\")")
      end
    end

    # 例外の文での self の呼び方
    def receiver(n)
      d = enclosing(n, Prism::DefNode)
      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::SingletonClassNode)
      inside = (@callers ||= @nodes.grep(Prism::CallNode).group_by(&:name)).fetch(d.name, []).any? { |x| enclosing(x, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode).then { |k| !k.nil? && !(k.is_a?(Prism::BlockNode) && !enclosing(k, Prism::ClassNode, Prism::ModuleNode)) } }
      @moving = code.match?(/\b(?:instance_e(?:val|xec)|(?:class|module)_e(?:val|xec)|define_\w*method|send|Struct|Data)\b/n) if @moving.nil?
      return "main" if c.nil? && !inside && !@moving
      return "#{c.is_a?(Prism::ClassNode) ? "class" : "module"} #{c.constant_path.slice}" if d.receiver.is_a?(Prism::SelfNode) && (c.is_a?(Prism::ClassNode) && @nodes.grep(Prism::ClassNode).none?(&:superclass) || c.is_a?(Prism::ModuleNode)) && enclosing(c, Prism::ClassNode, Prism::ModuleNode).nil?
      return "an instance of \#{self.class}" if c.is_a?(Prism::ClassNode) && d.receiver.nil?

      described("self")
    end

    def guard(n, d, missing)
      flag = "$#{PREFIX}def_#{n.name.to_s.sub("?", "_p").sub("!", "_b")}"
      @edits[n] = -> { "(#{flag} ? #{inner(n)} : #{missing})" }
      @edits[d] = -> { inner(d) + "; #{flag} = true".b }
    end

    # n を囲むブロックの self が main でないことがあるか
    def rebound?(n)
      while (n = enclosing(n, Prism::BlockNode, Prism::LambdaNode))
        c = @parent[n]
        return true if c.is_a?(Prism::CallNode) && %i[new define class_eval module_eval class_exec module_exec define_singleton_method].include?(c.name)
      end
      false
    end
  end

  # クラスの本体の `alias new old` のうち、old が同じ本体の def でないもの（前に開いた本体・上のクラス・include したモジュールのメソッド、
  # attr_reader）を、old の中身を写した def にする。
  #
  #   class A; def f = 1; end          class A; def f = 1; end
  #   class B < A; alias g f; end      class B < A; def g = 1; end
  class InheritedAliasPass < Pass
    include MethodTable

    HIDDEN = /\b(?:__method__|caller|backtrace|source_location|super_method|owner|method|instance_method|original_name|methods|instance_methods|prepend|undef|undef_method|remove_method|class_eval|define_method|method_missing)(?!\w)/n

    private

    def plan
      bodies = spaces.values.flatten.flat_map { |c| body_of(c) }
      # `attr :x` は attr_reader と同じ
      bodies.each { |s| @edits[s] = -> { "attr_reader #{arguments(s).map(&:slice).join(", ")}" } if s.is_a?(Prism::CallNode) && s.name == :attr && s.receiver.nil? && arguments(s).any? && arguments(s).all?(Prism::SymbolNode) }
      sites = bodies.filter_map { |s| (names = alias_names(s)) && [s, *names] }
      singles = bodies.select { |s| s.is_a?(Prism::SingletonClassNode) && s.expression.is_a?(Prism::SelfNode) }
      return if sites.empty? && singles.empty? || code.match?(HIDDEN) || @nodes.grep(Prism::DefNode).any? { |n| HOOK_DEFS.include?(n.name) }

      sites.each do |s, new, old|
        c = enclosing(s, Prism::ClassNode, Prism::ModuleNode)
        if body_of(c).take_while { !_1.equal?(s) }.any? { |x| x.is_a?(Prism::DefNode) && x.name == old && x.receiver.nil? }
          @edits[s] = -> { "alias_method #{new.inspect}, #{old.inspect}" } if s.is_a?(Prism::CallNode) && arguments(s).any?(Prism::StringNode)
          next
        end

        src = found(c, old, s)
        # alias したメソッドの見え方は、文の置き場所でなく old で決まる
        next if src && !(public_here?(s) && public_here?(src) && @nodes.grep(Prism::CallNode).none? { |n| hides?(n, old) })

        t = src && copied(src, new, old, c)
        @edits[s] = -> { instance_exec(&t) + blank(s) } if t
      end
      singles.each { |k| singleton_aliases(k) }
    end

    # `class << self` の中の、同じところに書いた def の別名
    def singleton_aliases(k)
      body_of(k).each_with_index do |s, i|
        next unless (names = alias_names(s))

        c = enclosing(k, Prism::ClassNode, Prism::ModuleNode)
        d = body_of(k).take(i).reverse.find { |x| x.is_a?(Prism::DefNode) && x.name == names[1] || alias_names(x)&.first == names[1] }
        t = d.is_a?(Prism::DefNode) && d.receiver.nil? && copied(d, *names, c)
        @edits[s] = -> { instance_exec(&t) + blank(s) } if t
      end
    end

    def alias_names(s)
      as = if s.is_a?(Prism::AliasMethodNode) then [s.new_name, s.old_name]
           elsif s.is_a?(Prism::CallNode) && s.name == :alias_method && s.receiver.nil? then arguments(s)
           end
      as && as.size == 2 && names_of(as)
    end

    # 文 s が、private などの文の後でも引数でもないか
    def public_here?(s)
      return false unless @parent[s].is_a?(Prism::StatementsNode)

      last = @parent[s].body.take_while { !_1.equal?(s) }.select { |x| x.is_a?(Prism::CallNode) && %i[private protected public module_function].include?(x.name) && x.receiver.nil? && x.arguments.nil? }.last
      last.nil? || last.name == :public
    end

    # 名前 m の見え方を、後から変えるか
    def hides?(n, m) = n.is_a?(Prism::CallNode) && %i[private protected module_function].include?(n.name) && n.receiver.nil? && !n.arguments.nil? && (names_of(arguments(n)) || [m]).include?(m)

    # s の時点で、c の値の old の定義（def か attr_* の文）。決まらなければ nil
    def found(c, old, s)
      return nil if @nodes.of(Prism::DefNode, Prism::CallNode).any? { |n| (n.is_a?(Prism::DefNode) && n.name == old || n.is_a?(Prism::CallNode) && n.name == :include) && !steady?(n) }

      name = c.name
      seen = []
      while name && !seen.include?(name)
        seen << name
        cs = (spaces[name] || return).select { _1.location.start_offset <= s.location.start_offset }
        [*cs.flat_map { |x| body_of(x) }].reverse_each do |x|
          next if x.location.start_offset >= s.location.start_offset
          return x if gives?(x, old)
          return nil if (other = alias_names(x)) && other[0] == old
        end
        mods = cs.flat_map { |x| body_of(x) }.select { |x| x.is_a?(Prism::CallNode) && x.name == :include && x.receiver.nil? && x.location.start_offset < s.location.start_offset }.flat_map { |x| arguments(x) }
        return nil unless mods.all? { |m| m.is_a?(Prism::ConstantReadNode) }

        # 上のクラスがもう混ぜているモジュールは、混ぜ直しても入らない
        again = mods.to_h { |m| [m, above?(name, m)] }
        return nil if again.value?(:unknown)

        mods = mods.reject { |m| again[m] }
        givers = mods.flat_map { |m| mixed_in(m.name, old) || (return nil) }
        return givers[0] if givers.size == 1 && gives?(givers[0], old) && givers[0].location.start_offset < s.location.start_offset
        return nil if givers.any?

        up = cs.filter_map { |x| x.superclass if x.is_a?(Prism::ClassNode) }[0]
        return nil unless up.nil? || up.is_a?(Prism::ConstantReadNode)
        name = up&.name
      end
      nil
    end

    # クラス name が include する m を、上のクラスがその前に混ぜているか。後で混ぜるか、どのモジュールを混ぜたか決まらなければ :unknown
    def above?(name, m)
      seen = [name]
      while (up = spaces[name]&.filter_map { |x| x.superclass if x.is_a?(Prism::ClassNode) }&.first)
        return :unknown unless up.is_a?(Prism::ConstantReadNode)
        return nil if seen.include?(name = up.name)

        seen << name
        calls = (spaces[name] || []).flat_map { |x| body_of(x) }.select { |x| x.is_a?(Prism::CallNode) && %i[include prepend].include?(x.name) && x.receiver.nil? }
        found = calls.find { |x| arguments(x).any? { |a| !a.is_a?(Prism::ConstantReadNode) || a.name == m.name || brings?(a.name, m.name) } }
        next if found.nil?
        return found.location.start_offset < m.location.start_offset && arguments(found).all?(Prism::ConstantReadNode) ? true : :unknown
      end
    end

    # モジュール k が、m を include しているか
    def brings?(k, m, seen = [])
      return false if seen.include?(k) || !spaces[k]

      seen << k
      used = spaces[k].flat_map { |b| body_of(b) }.select { |x| x.is_a?(Prism::CallNode) && %i[include prepend].include?(x.name) }.flat_map { |x| arguments(x) }
      used.any? { |a| !a.is_a?(Prism::ConstantReadNode) || a.name == m || brings?(a.name, m, seen) }
    end

    # include したモジュール name の、old の定義の並び。ほかのモジュールを混ぜていれば nil
    def mixed_in(name, old)
      return Object.const_defined?(name) && Object.const_get(name).method_defined?(old) ? nil : [] unless spaces[name]

      all = spaces[name].flat_map { |b| body_of(b) }
      all.any? { |x| x.is_a?(Prism::CallNode) && %i[include prepend].include?(x.name) } ? nil : all.select { |x| gives?(x, old) || alias_names(x)&.first == old }
    end

    # いつも動く文か
    def steady?(n) = @parent[n].is_a?(Prism::StatementsNode) && (top?(n) || (space?(@parent[@parent[n]]) && top?(@parent[@parent[n]])) || (@parent[@parent[n]].is_a?(Prism::SingletonClassNode)))

    def gives?(x, m)
      case x
      when Prism::DefNode then x.receiver.nil? && x.name == m
      when Prism::CallNode
        made = { attr: [""], attr_reader: [""], attr_accessor: ["", "="], attr_writer: ["="] }[x.name] || []
        x.receiver.nil? && arguments(x).any? { |a| a.respond_to?(:unescaped) && made.any? { a.unescaped + _1 == m.to_s } }
      end
    end

    def copied(d, new, old, c)
      return -> { old.end_with?("=") ? "def #{new}(v); @#{old} v; end" : "def #{new}; @#{old}; end" } unless d.is_a?(Prism::DefNode)

      from = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      inside = descendants(d)
      return nil if heredocs_in?(d) || inside.any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) || n.is_a?(Prism::DefNode) && !n.equal?(d) || n.class.name.include?("ClassVariable") }
      # 写した先では、定数の見つかるところが変わる
      own = @nodes.filter_map { |n| n.name if (n.is_a?(Prism::ConstantWriteNode) || space?(n)) && (up = enclosing(n, Prism::ClassNode, Prism::ModuleNode)) && [from.name, c.name].include?(up.name) }
      return nil if from.name != c.name && inside.any? { |n| n.is_a?(Prism::ConstantReadNode) && own.include?(n.name) }

      -> { "def #{new}".b + one_line(render(d.location.start_offset, d.location.end_offset, d.compact_child_nodes)).then { |t| t.byteslice(d.name_loc.end_offset - d.location.start_offset..) } }
    end
  end
end
