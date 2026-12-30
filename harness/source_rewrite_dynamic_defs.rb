# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # 条件・繰り返し・式・メソッドの中に書いた def と class を、いつも動く定義と、どの定義が効いているかを覚えるグローバル変数に分ける
  # （docs/decisions/2026-12-24-dynamic-definitions.md）。
  #
  #   def go(a) = a                    $__sr_1 = 1; def go(a); if $__sr_1.equal?(1); a; else; a + 1; end; end
  #   def go(a) = a + 1 if c           ($__sr_1 = 2; :go) if c
  #
  # def の文が動いたときに番号を変えるので、呼び出しは、いつでも最後に動いた def の本体を動かす。
  class DynamicDefPass < Pass
    include MethodTable

    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze
    SCOPES = [*SPACES, Prism::SingletonClassNode, Prism::DefNode, Prism::ProgramNode].freeze
    BLOCKS = [Prism::BlockNode, Prism::LambdaNode].freeze
    # ブロックを、ほかの self やクラスの中で動かすメソッド
    EVALS = %i[class_eval module_eval class_exec module_exec instance_eval instance_exec define_method define_singleton_method new define refine].freeze
    # def があるかどうかで、組み込みの動きが変わる名前（値を返して「定義がない」とは言えない）
    ASKED = %i[to_ary to_str to_int to_hash to_proc to_path to_io to_a to_sym to_r to_c to_f to_i to_enum coerce each respond_to? respond_to_missing? method_missing deconstruct deconstruct_keys initialize_dup initialize_clone begin end exception call to_open marshal_dump marshal_load encode_with to_json <=> === hash eql? ! != =~].freeze
    # 条件の中で開き直しても読む組み込みのクラス。例外の文面で、値の名前が `an instance of C` になるもの
    REOPENED = %i[Integer Float String Symbol Array Hash Range].freeze
    # 同じく、`class C`・`module M` になるもの
    SPACE_CLASSES = %i[Class Module].freeze
    # 名前の値からメソッドを呼ぶか、尋ねるもの
    BY_NAME = %i[send public_send __send__ respond_to? method_defined? public_method_defined? private_method_defined? protected_method_defined? inject reduce to_enum enum_for each_entry].freeze
    PUBLISHED = %i[private public protected module_function private_class_method public_class_method].freeze
    # メソッドの一覧・置き場所・書いた行や、変数の一覧を見せるもの
    HIDDEN = /\b(?:global_variables|__LINE__|ruby2_keywords|local_variables|remove_method|undef_method|undef|instance_methods|public_instance_methods|private_instance_methods|protected_instance_methods|undefined_instance_methods|methods|public_methods|private_methods|protected_methods|singleton_methods|super_method|owner|source_location|__method__|caller|caller_locations|backtrace|refine|using|TracePoint|set_trace_func|ObjectSpace|const_missing|remove_const|const_set|eval|binding|BasicObject|Ractor|Marshal|full_message|detailed_message|method_missing)(?!\w)/n
    # メソッドの値を作るもの。後で定義が変わっても、作ったときの本体を動かす
    CAPTURES = %i[method public_method singleton_method instance_method public_instance_method].freeze

    # def の置き場所。path はクラスの名前の並び、single はクラス自身のメソッドか
    Key = Struct.new(:path, :single, :name)

    private

    def plan
      @dynamic = @nodes.select { |n| (n.is_a?(Prism::DefNode) || SPACES.include?(n.class)) && !still?(n) }
      return if @dynamic.empty? || code.match?(HIDDEN) || error_parts_read? || helpers_redefined?
      raise GiveUp if @nodes.of(Prism::DefNode, Prism::SingletonClassNode).any? { |n| (n.is_a?(Prism::DefNode) && HOOK_DEFS.include?(n.name)) || n.is_a?(Prism::SingletonClassNode) && !n.expression.is_a?(Prism::SelfNode) }

      @before = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      @first = {}.compare_by_identity
      @nodes.grep(Prism::CallNode).each { |c| @edits[c] = -> { "(#{inner(c.block.body)}#{"\n" * (c.slice.b.count("\n") - c.block.body.slice.b.count("\n"))})" } if outside?(c) }
      @moved = {}.compare_by_identity
      @dynamic.reject { _1.is_a?(Prism::DefNode) }.group_by { |c| path(c) }.sort_by { |p, _| p.size }.each { |p, cs| classes(p, cs) unless cs.all? { inside_moved?(_1) } }
      @groups = @nodes.grep(Prism::DefNode).reject { inside_moved?(_1) }.group_by { |d| key(d) }
      @groups.each { |k, ds| methods(k, ds) if ds.any? { @dynamic.include?(_1) } }
      place
    end

    # トップレベルから、クラスの本体の文だけをたどって着くか
    def still?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::ProgramNode)
      return still?(up) if up.is_a?(Prism::StatementsNode) || SPACES.include?(up.class) || up.is_a?(Prism::SingletonClassNode)
      # `private def f`
      return still?(@parent[up]) if n.is_a?(Prism::DefNode) && up.is_a?(Prism::ArgumentsNode) && @parent[up].receiver.nil? && PUBLISHED.include?(@parent[up].name)

      n.is_a?(Prism::CallNode) && up.is_a?(Prism::ArgumentsNode) && @parent[up].receiver.nil? && PUBLISHED.include?(@parent[up].name) && still?(@parent[up])
    end

    def inside_moved?(n)
      n = @parent[n] while n && !@moved[n]
      !n.nil?
    end

    # n を囲むクラスの名前の並び。中身を別の self で動かすブロックの中なら、決まらない
    def path(n)
      names = SPACES.include?(n.class) ? [own_name(n)] : []
      up = n
      while (up = @parent[up])
        return known(@parent[up].receiver, []) + names if up.is_a?(Prism::BlockNode) && outside?(@parent[up])
        raise GiveUp if up.is_a?(Prism::BlockNode) && @parent[up].is_a?(Prism::CallNode) && EVALS.include?(@parent[up].name) && !same_self_new?(@parent[up])

        names.unshift(own_name(up)) if SPACES.include?(up.class)
      end
      names
    end

    # `Hash.new { … }` のように、書いた場所の self のままブロックを動かす new か
    def same_self_new?(c) = c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && %i[Hash Array Proc].include?(c.receiver.name)

    # メソッドや条件の中の `K.class_eval do def f … end` か。def と、self で変わらない値だけのもの
    def outside?(c)
      return false unless c.is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(c.name) && c.receiver.is_a?(Prism::ConstantReadNode) && c.block.is_a?(Prism::BlockNode)

      b = c.block
      b.parameters.nil? && b.locals.empty? && c.arguments.nil? && !c.safe_navigation? && b.body.is_a?(Prism::StatementsNode) && b.body.body.all? { |s| s.is_a?(Prism::DefNode) || constant?(s) && descendants(s).none?(Prism::SelfNode) } &&
        b.body.body.any?(Prism::DefNode) && @nodes.grep(Prism::DefNode).none? { |d| d.name == c.name } && same_scope?(b, c.receiver.name)
    end

    # ブロックの中の定数とクラス変数は、クラスでなく書いた場所からたどる。クラスの中に書いても同じものを指すときだけ
    def same_scope?(b, k)
      inner = descendants(b)
      return false if inner.any? { |x| x.class.name.include?("::ClassVariable") }

      names = inner.grep(Prism::ConstantReadNode).map(&:name)
      return false if CORE_NAMES.include?(k) && names.any? { |x| Object.const_get(k).const_defined?(x, false) }

      @nodes.none? { |x| (x.is_a?(Prism::ConstantWriteNode) || SPACES.include?(x.class)) && names.include?(x.name) && enclosing(x, *SPACES) }
    end

    def own_name(c) = c.constant_path.is_a?(Prism::ConstantReadNode) ? c.name : raise(GiveUp)

    def key(d)
      scope = enclosing(d, *SCOPES)
      case d.receiver
      when nil
        raise GiveUp if scope.is_a?(Prism::DefNode) && enclosing(scope, Prism::SingletonClassNode)
        Key.new(path(d), scope.is_a?(Prism::SingletonClassNode), d.name)
      when Prism::SelfNode
        Key.new(path(d), scope.is_a?(Prism::DefNode) || scope.is_a?(Prism::SingletonClassNode) ? d : true, d.name)
      when Prism::ConstantReadNode then Key.new(known(d.receiver, path(d)), true, d.name)
      else Key.new([], d, d.name)
      end
    end

    # 定数の名前が指すクラスの、名前の並び
    def known(c, from)
      paths = @nodes.select { SPACES.include?(_1.class) }.map { path(_1) }
      from.size.downto(0) { |i| return from.take(i) + [c.name] if paths.include?(from.take(i) + [c.name]) }
      [c.name]
    end

    # n を含む、クラスの本体（かトップレベル）の文のうち、いつも動くもの
    def anchor(n)
      n = @parent[n] until @parent[n].is_a?(Prism::StatementsNode) && still?(n) && !@parent[@parent[n]].is_a?(Prism::SingletonClassNode)
      n
    end

    def start(n) = n.location.start_offset

    # --- クラス ---

    # 条件の中のクラス cs。前に、いつも動く定義があれば開き直し、なければ新しいクラス
    def classes(path, cs)
      all = @nodes.select { |n| SPACES.include?(n.class) && path(n) == path }
      return cs.each { |c| core_reopen(c, path[0]) } if path.size == 1 && CORE_NAMES.include?(path[0])
      return cs.each { |c| mismatch(c, path) } if cs.all? { |c| mismatch?(c, all[0], path) }
      raise GiveUp if all.map(&:class).uniq.size > 1

      if still?(all[0])
        raise GiveUp if cs.any? { |c| c.is_a?(Prism::ClassNode) && c.superclass && !(c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.slice == all[0].superclass&.slice) }
        cs.each { |c| reopen(c) }
      else
        fresh(path, cs, all)
      end
    end

    # 条件の中で開き直す組み込みのクラス。中身がふつうの def だけのもの
    def core_reopen(c, name)
      raise GiveUp unless c.is_a?(Prism::ClassNode) && c.superclass.nil? && (REOPENED.include?(name) || SPACE_CLASSES.include?(name) && !method_names.intersect?(%i[name inspect is_a?])) && body(c).all? { |s| s.is_a?(Prism::DefNode) && s.receiver.nil? }

      (@cores ||= []) << name
      reopen(c)
    end

    # c が、いつも動く前の定義 first（か、クラスでない値を入れた定数）と違う種類か
    def mismatch?(c, first, path)
      return true if first.class != c.class && still?(first) && start(first) < start(c)

      writes = @nodes.grep(Prism::ConstantWriteNode).select { |n| n.name == path[0] }
      path.size == 1 && writes.size == 1 && @parent[@parent[writes[0]]].is_a?(Prism::ProgramNode) && start(writes[0]) < start(c) && constant?(writes[0].value)
    end

    # 種類の違う `class C` は TypeError になる。message には前の定義の場所が入るので、見せないところだけ
    def mismatch(c, path)
      raise GiveUp if code.match?(/\b(?:cause|full_message)\b|\$!|\$ERROR_INFO/n)
      # 上のクラスの式は、種類を調べる前に動く。StringIO は、読み込んでいなければ NameError になる
      raise GiveUp if c.is_a?(Prism::ClassNode) && c.superclass && !(c.superclass.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.superclass.name) && c.superclass.name != :StringIO)

      r = c
      r = @parent[r] until r.nil? || r.is_a?(Prism::RescueModifierNode) || r.is_a?(Prism::DefNode) || r.is_a?(Prism::BeginNode) && r.rescue_clause
      caught = r.is_a?(Prism::RescueModifierNode) ? inside?(c, r.expression) : r.is_a?(Prism::BeginNode) && inside?(c, r.statements) && catches?(r.rescue_clause)
      raise GiveUp unless caught

      @moved[c] = true
      @edits[c] = -> { "raise(TypeError, \"#{path[0]} is not a #{c.is_a?(Prism::ClassNode) ? "class" : "module"}\")" }
    end

    # はじめの rescue が TypeError を受け取り、その例外を変数に入れず、投げ直しもしないか
    def catches?(clause)
      clause.reference.nil? && !clause.slice.b.match?(/\b(?:raise|fail)\b/n) &&
        (clause.exceptions.empty? || clause.exceptions.any? { |e| %w[TypeError StandardError Exception].include?(e.slice) })
    end

    def inside?(c, n) = n && start(n) <= start(c) && c.location.end_offset <= n.location.end_offset

    # 開き直すクラス。中身は def だけで、def の文がそれぞれ番号を変える
    def reopen(c)
      raise GiveUp unless body(c).all? { |s| s.is_a?(Prism::DefNode) || constant?(s) && value(s, c) }

      @edits[c] = lambda do
        t = body(c).map { |s| s.is_a?(Prism::DefNode) ? instance_exec(&@edits[s]) : value(s, c) }.join("; ")
        "(#{t.empty? ? "nil" : t}#{"\n" * [c.slice.b.count("\n") - t.count("\n"), 0].max})"
      end
    end

    def body(c)
      return [] if c.body.nil?

      c.body.is_a?(Prism::StatementsNode) ? c.body.body : raise(GiveUp)
    end

    # 新しいクラス。クラスはいつも作っておき、名前が読めるかどうかをグローバル変数で覚える
    def fresh(path, cs, all)
      raise GiveUp unless path.size == 1 && cs.map(&:class).uniq.size == 1 && cs.all?(Prism::ClassNode) || path.size == 1 && cs.all?(Prism::ModuleNode)
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == path[0] } || code.match?(/\bconst_|\bconstants\b|\bsubclasses\b/n)

      up = cs[0].is_a?(Prism::ClassNode) ? cs.map { _1.superclass&.slice } : [nil]
      raise GiveUp unless up.uniq.size == 1 && (all - cs).all? { |c| c.is_a?(Prism::ModuleNode) || c.superclass&.slice == up[0] || c.superclass.nil? && up[0].nil? }
      raise GiveUp unless up[0].nil? || (cs[0].superclass.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(cs[0].superclass.name) || defined_before?(cs[0])))

      flag = "$#{temp}"
      (@flags ||= {})[path[0]] = flag
      at = anchor(cs[0])
      word = cs[0].is_a?(Prism::ClassNode) ? "class" : "module"
      if all.size == 1 && body(cs[0]).all? { |s| declares?(s) }
        @moved[cs[0]] = true
        @before[at] << -> { one_line(inner(cs[0])) }
        @edits[cs[0]] = -> { switch(cs[0], "#{flag} = true", value_used?(cs[0]) ? value(body(cs[0]).last, cs[0]) : nil) }
      else
        @before[at] << -> { "#{word} #{path[0]}#{" < #{up[0]}" if up[0]}; end" }
        cs.each { |c| reopen(c) }
        cs.each { |c| @first[c] = "#{flag} = true" }
      end
      (all - cs).each { |c| @first[anchor(c)] = "#{flag} = true" }
      reads(path[0], all).each { |r| @edits[r] = -> { "(#{flag} ? #{path[0]} : raise(NameError, \"uninitialized constant #{path[0]}\"))" } }
    end

    # 上のクラスが、at より前のいつも動く文か、先に動かす定義にあるか
    def defined_before?(c)
      name = c.superclass.name
      @nodes.any? { |n| SPACES.include?(n.class) && path(n) == [name] && start(n) < start(c) && (still?(n) || @before.any? { |a, _| start(a) <= start(anchor(c)) && anchor(n).equal?(a) }) }
    end

    # 動かしても、クラスの中身を決めるだけの文
    def declares?(s)
      case s
      when Prism::DefNode then s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)
      when Prism::CallNode
        s.receiver.nil? && s.block.nil? && %i[attr_reader attr_writer attr_accessor private public protected].include?(s.name) && arguments(s).all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::DefNode) }
      when *SPACES then body(s).all? { |x| declares?(x) } && (s.is_a?(Prism::ModuleNode) || s.superclass.nil?) && reads(own_name(s), [s]).empty?
      else constant?(s)
      end
    end

    # クラス c の本体の文の値
    def value(s, c)
      return own_name(c).to_s if s.is_a?(Prism::SelfNode)
      raise GiveUp if s && !s.is_a?(Prism::DefNode) && descendants(s).any?(Prism::SelfNode)

      case s
      when nil then "nil"
      when Prism::DefNode then ":#{s.name}"
      when Prism::CallNode then raise(GiveUp)
      else s.slice
      end
    end

    # クラスがあるとは限らないところで名前を読む式
    def reads(name, all)
      @nodes.grep(Prism::ConstantReadNode).select do |n|
        next false unless n.is_a?(Prism::ConstantReadNode) && n.name == name && all.none? { |c| c.constant_path.equal?(n) }

        up = @parent[n]
        # モジュールの中の、同じ名前の別のクラス
        next false if SPACES.include?(up.class) && up.constant_path.equal?(n)
        raise GiveUp if other_constant?(name, n)

        above = up.is_a?(Prism::ClassNode) && !@dynamic.include?(up)
        next needed_above(up, name) if above && stated?(up, name)
        raise GiveUp if above || up.is_a?(Prism::RescueNode) || up.is_a?(Prism::ConstantPathNode) || up.is_a?(Prism::DefinedNode) || enclosing(n, Prism::DefinedNode)
        raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.receiver.equal?(n) }

        !up.is_a?(Prism::ClassNode) && all.none? { |c| after?(n, c) }
      end
    end

    # n が、モジュールの中に書いた同じ名前の定数を読むことがあるか
    def other_constant?(name, n)
      return false if enclosing(n, *SPACES).nil?

      early = enclosing(n, Prism::DefNode, *BLOCKS).nil?
      @nodes.of(*SPACES, Prism::ConstantWriteNode).any? { |x| x.name == name && enclosing(x, *SPACES) && !(early && start(n) < start(x)) }
    end

    # いつも動く `class C < name` か。上のクラス name がまだなければ、そこで NameError になる
    def stated?(c, name) = still?(c) && @parent[c].is_a?(Prism::StatementsNode) && c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.name == name && enclosing(c, Prism::SingletonClassNode).nil?

    # 上のクラスを読む前に尋ねる文を置く。読むところそのものは書き換えない
    def needed_above(c, name)
      shown = [*path(c)[0..-2], name].join("::")
      @before[c] << -> { "#{@flags.fetch(name)} ? nil : raise(NameError, \"uninitialized constant #{shown}\")" }
      false
    end

    # c の文の後に、同じ並びか、その中にある（だから c は必ず動いている）
    def after?(n, c)
      return true if descendant?(n, c)

      list = @parent[c]
      return false unless list.is_a?(Prism::StatementsNode) && start(c) < start(n)

      up = n
      while (up = @parent[up])
        return true if up.equal?(list)
        return false if up.is_a?(Prism::DefNode) && still?(up)
      end
      false
    end

    def descendant?(n, c)
      n = @parent[n] while n && !n.equal?(c)
      !n.nil?
    end

    # --- メソッド ---

    def methods(key, ds)
      raise GiveUp if key.single.is_a?(Prism::DefNode) || ds.any? { |d| heredocs_in?(d) }
      raise GiveUp if key.path.size == 1 && CORE_NAMES.include?(key.path[0]) && !@cores&.include?(key.path[0]) && !new_core_method?(key, ds)
      # もとのメソッドを、足した def の中から呼ぶ形になるので、呼び出し元の `$~` に残らない
      raise GiveUp if core?(key) && GeneratorPass::MATCHING.include?(key.name) && code.match?(/\$[~&`'+1-9]|\$LAST_MATCH_INFO|\blast_match\b/n)
      raise GiveUp if @nodes.of(Prism::AliasMethodNode, Prism::CallNode).any? { |n| other_definition?(n, key.name) && !elsewhere?(n, key) }

      maybe = @dynamic.include?(ds[0])
      raise GiveUp if captured?(key.name) || maybe && !answered?(key) && (ASKED.include?(key.name) || mentioned?(key.name))
      # module_function の def は、モジュールと、include したクラスの両方のメソッドになる
      raise GiveUp if maybe && (ds.any? { |d| visibility(d) == :module_function } || @nodes.grep(Prism::CallNode).any? { |n| n.name == :module_function && arguments(n).any? })
      # モジュールの def がまだないときは、include したクラスの、ほかの上のメソッドに進む
      raise GiveUp if maybe && module?(key.path) && @nodes.of(Prism::DefNode, Prism::CallNode).any? { |n| defines?(n, key.name) && !ds.include?(n) }
      # どの def も、同じ見え方のところにあるか
      raise GiveUp if ds.any? { |d| hidden?(d) } && !same_visibility?(ds)

      # `private :f` は、その時までに f がなければ NameError になり、後から動く def は、見え方を付け直す
      raise GiveUp if named_visibility?(key.name)
      # トップレベルの def と、Object を開いた def は、同じメソッドを置き換え合う
      raise GiveUp if key.path.empty? && !key.single && @nodes.grep(Prism::DefNode).any? { |d| d.name == key.name && !ds.include?(d) && %i[Object Kernel BasicObject].include?(enclosing(d, *SPACES)&.name) }

      flag = "$#{temp}"
      ds.each_with_index { |d, i| @edits[d] = -> { switch(d, "#{flag} = #{i + 1}", ":#{symbol(d.name)}") } }
      made = -> { definition(key, ds, flag, maybe) }
      # 組み込みのクラスの def は、番号が変わるまでもとのメソッドを呼ぶので、どの呼び出しよりも前に置ける
      at = core?(key) ? @root.statements.body[0] : anchor(ds[0])
      if maybe
        @before[at] << -> { opened(key, ds[0], at, made.call) }
      else
        rest = @edits[ds[0]]
        raise GiveUp unless rest && @parent[ds[0]].is_a?(Prism::StatementsNode)
        @edits[ds[0]] = -> { "#{flag} = 1; #{made.call}#{blank(ds[0])}" }
      end
    end

    # 文 set を動かして値 v を返す、n の代わりの文面
    def switch(n, set, v)
      return "#{set}#{blank(n)}" unless value_used?(n)

      "(#{set}; #{v}#{blank(n)})"
    end

    def module?(path) = @nodes.grep(Prism::ModuleNode).any? { |n| path(n) == path }

    def symbol(name) = name.to_s.match?(/\A[A-Za-z_]\w*[?!=]?\z/) ? name.to_s : name.to_s.inspect

    # 名前 m を、def でない書き方で定義するか
    def other_definition?(n, m)
      case n
      when Prism::AliasMethodNode then [n.new_name, n.old_name].any? { !_1.respond_to?(:unescaped) || _1.unescaped == m.to_s }
      when Prism::CallNode
        return arguments(n).any? { |a| !a.respond_to?(:unescaped) || a.unescaped == m.to_s } if %i[alias_method define_method define_singleton_method].include?(n.name)

        %i[attr_reader attr_writer attr_accessor attr].include?(n.name) && arguments(n).any? { |a| a.respond_to?(:unescaped) && [a.unescaped, "#{a.unescaped}="].include?(m.to_s) }
      end
    end

    # respond_to_missing? は、どのオブジェクトにもあって false を返すので、まだ動いていない def を「ある」ことにしても、答えも呼び方も変わらない
    def answered?(key) = key.name == :respond_to_missing? && !key.single && !key.path.empty?

    # other_definition? が見つけた n は、ほかのクラスの本体の文で、この名前を作るだけか。上のクラスやモジュールのものは、defines? が見る
    def elsewhere?(n, key)
      c = enclosing(n, *SCOPES)
      return false unless SPACES.include?(c.class) && @parent[@parent[n]].equal?(c) && path(c) != key.path
      return true if n.is_a?(Prism::CallNode) && n.name != :alias_method

      old = n.is_a?(Prism::AliasMethodNode) ? n.old_name : arguments(n)[1]
      old.respond_to?(:unescaped) && old.unescaped != key.name.to_s && (n.is_a?(Prism::AliasMethodNode) || arguments(n)[0].respond_to?(:unescaped))
    end

    # 名前 m の値を、メソッドの名前として使うか。使うところの名前が値で決まるときは、同じ名前の値がどこかにあれば使うとみなす
    def mentioned?(m)
      asks = @nodes.grep(Prism::CallNode).select { |n| BY_NAME.include?(n.name) }
      return true if asks.any? { |n| arguments(n)[0].respond_to?(:unescaped) && arguments(n)[0].unescaped == m.to_s }

      open = asks.any? { |n| arguments(n).any? && !arguments(n)[0].respond_to?(:unescaped) } || @nodes.grep(Prism::CallNode).any? { |n| n.name == :to_proc }
      @nodes.any? do |n|
        next open if n.is_a?(Prism::InterpolatedStringNode) || n.is_a?(Prism::InterpolatedSymbolNode)

        (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == m.to_s && (open || @parent[n].is_a?(Prism::BlockArgumentNode))
      end
    end

    # いつも開く組み込みのクラスの本体で、条件の中や、ほかのメソッドの中に書いた def か。そのクラスにも、その上と下のどの組み込みのクラスにも
    # ない名前なら、def が動くまでは NoMethodError になるだけ
    def new_core_method?(key, ds)
      return false unless !key.single && [*REOPENED, :Numeric].include?(key.path[0]) && @dynamic.include?(ds[0]) && ds.none? { |d| hidden?(d) }

      k = Object.const_get(key.path[0])
      below = CORE_NAMES.filter_map { |x| Object.const_get(x) if Object.const_defined?(x) }.grep(Class).select { |c| c <= k }
      return false if [k, *below].any? { |c| c.method_defined?(key.name) || c.private_method_defined?(key.name) }

      # まだないメソッドへの super は、文面の違う NoMethodError になる
      !code.match?(/\brescue\b/n) || @nodes.of(Prism::SuperNode, Prism::ForwardingSuperNode).none? { |n| enclosing(n, Prism::DefNode)&.name == key.name }
    end

    # `method(:m).call` は、値を作ったすぐ後に動く
    def captured?(m)
      @nodes.grep(Prism::CallNode).any? { |n| CAPTURES.include?(n.name) && !called_at_once?(n) && arguments(n).any? { |a| !a.is_a?(Prism::SymbolNode) || a.unescaped == m.to_s } }
    end

    def called_at_once?(n) = n.name == :method && (up = @parent[n]).is_a?(Prism::CallNode) && up.name == :call && up.receiver.equal?(n) && up.arguments.nil? && up.block.nil?

    # 見え方を変える文の後か、`private def f` のように、見え方を変える呼び出しの引数にある def
    def hidden?(d) = published?(d) || visibility(d)

    def published?(d) = @parent[d].is_a?(Prism::ArgumentsNode) && (c = @parent[@parent[d]]).is_a?(Prism::CallNode) && PUBLISHED.include?(c.name)

    # 見え方を変える呼び出しの引数に、名前 m か、文面から決まらない名前があるか
    def named_visibility?(m)
      @nodes.grep(Prism::CallNode).select { |n| PUBLISHED.include?(n.name) }.flat_map { |n| arguments(n) }.flat_map { |a| a.is_a?(Prism::ArrayNode) ? a.elements : [a] }.any? do |a|
        next a.unescaped == m.to_s if a.respond_to?(:unescaped)

        !a.is_a?(Prism::DefNode) && !(a.is_a?(Prism::CallNode) && a.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(a.name))
      end
    end

    def visibility(d)
      c = enclosing(d, *SCOPES)
      return nil unless SPACES.include?(c.class) || c.is_a?(Prism::SingletonClassNode)

      descendants(c).select { |s| s.is_a?(Prism::CallNode) && %i[private protected public module_function].include?(s.name) && s.receiver.nil? && s.arguments.nil? && start(s) < start(d) && enclosing(s, *SCOPES).equal?(c) }.last&.name
    end

    def same_visibility?(ds) = ds.none? { published?(_1) } && ds.map { visibility(_1) }.uniq.size == 1 && ds.map { enclosing(_1, *SCOPES) }.uniq(&:__id__).size == 1

    # 組み込みの名前に、このファイルが別の値を入れるか
    def own_core?(name) = @nodes.of(Prism::ConstantWriteNode, Prism::ConstantTargetNode).any? { |n| n.name == name }

    # 定義 text を、文 at の前に置くための形
    def opened(key, d, at, text)
      # at がクラスの文なら、その外側に置く
      here = SPACES.include?(at.class) ? path(at)[0..-2] : path(at)
      return text if here == key.path && !(key.path.empty? && key.single)
      return "class #{key.path[0]}; #{text}; end" if here.empty? && core?(key)
      raise GiveUp unless here.empty? && key.path.size == 1

      c = @nodes.find { |n| SPACES.include?(n.class) && path(n) == key.path }
      # `def m = Integer.class_eval do def f … end` だけで開く、組み込みのクラス（new_core_method? が、もとにない名前と確かめた）
      return "class #{key.path[0]}; #{text}; end" if c.nil? && REOPENED.include?(key.path[0]) && !own_core?(key.path[0])
      raise GiveUp if c.nil?
      raise GiveUp unless start(c) < start(at) || @before.key?(anchor(c))
      "#{c.is_a?(Prism::ClassNode) ? "class" : "module"} #{key.path[0]}; #{text}; end"
    end

    def definition(key, ds, flag, maybe)
      ds.each { |d| check(d, key) }
      own = key.single ? "self." : ""
      gone = maybe ? missing(key, ds) : nil
      params = ds.map { |d| d.parameters&.slice.to_s }.uniq
      # 定義がないときは、ここにある引数の並びと関係なく、NoMethodError が起きるか、上のメソッドが引数を受け取る
      loose = gone&.match?(/\A(?:raise|super|alias|#{PREFIX}out_of_model)/) && !fitting?(key.name, ds) && !(gone == "super" && passes_all?(params, key.name)) && !(gone.start_with?("raise(") && params == ["..."]) || gone == "init"
      base = gone == "alias" ? "#{temp}_#{SourceRewrite.plain_name(key.name)}" : nil
      if params.size == 1 && !clash?(ds) && !loose && base.nil?
        chosen = branches(ds.map { |d| bare_body(d) }, flag, gone)
        return "def #{own}#{key.name}#{"(#{flat(params[0])})" unless params[0].empty?}; #{chosen}; end"
      end

      raise GiveUp if ds.any? { |d| descendants(d).any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) } || d.parameters&.keywords&.any? || d.parameters&.keyword_rest }
      names = ds.map { "#{temp}_v" }
      block = base && @nodes.grep(Prism::CallNode).any? { |n| n.name == key.name && n.block } || ds.any? { |d| d.parameters&.block || descendants(d).any? { |n| n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && %i[block_given? proc lambda].include?(n.name)) } }
      count = ds.map { |d| only_required(d) }.uniq
      args = count.size == 1 && count[0] && !loose ? Array.new(count[0]) { temp } : ["*#{temp}"]
      args << "&#{temp}" if block
      versions = ds.zip(names).map { |d, n| "def #{own}#{n}#{"(#{flat(d.parameters.slice)})" if d.parameters}; #{bare_body(d)}; end" }
      gone = "#{base || "super"}(#{args.join(", ")})" if base || gone == "super"
      # BasicObject#initialize は、引数を受け取らない
      gone = "(#{args[0].delete("*")}.empty? ? nil : raise(ArgumentError, \"wrong number of arguments (given \#{#{args[0].delete("*")}.size}, expected 0)\"))" if gone == "init"
      gone = gone.sub(/\Araise_by\((.*), (raise.*)\)\z/) { "(#{args[0].delete("*")}.empty? ? #{$1} : #{$2})" } if gone
      pass = args.empty? ? "" : "(#{args.join(", ")})"
      "#{"alias #{base} #{key.name}; " if base}#{versions.join("; ")}; def #{own}#{key.name}#{pass}; #{branches(names.map { |n| "#{n}#{pass.empty? ? "()" : pass}" }, flag, gone)}; end"
    end

    # どの def の引数も `(*a)` で、受け取ったものを、そのままの super が上のメソッドに全部渡せるか。キーワードは Hash になる
    def passes_all?(params, m)
      params.size == 1 && params[0].match?(/\A\*[a-z_]\w*\z/) && @nodes.grep(Prism::CallNode).none? { |n| n.name == m && (n.block.is_a?(Prism::BlockArgumentNode) || arguments(n).any?(Prism::KeywordHashNode)) }
    end

    # m を呼ぶところの引数の数が、どれも ds に合うか
    def fitting?(m, ds)
      sizes = ds.map { |d| only_required(d) }.uniq
      return false unless sizes.size == 1 && sizes[0]

      @nodes.grep(Prism::CallNode).select { |n| n.name == m }.all? do |n|
        arguments(n).size == sizes[0] && arguments(n).none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } && !n.block.is_a?(Prism::BlockArgumentNode)
      end
    end

    def only_required(d)
      ps = d.parameters
      return 0 if ps.nil?

      ps.requireds.size if ps.requireds.all?(Prism::RequiredParameterNode) && ps.optionals.empty? && ps.rest.nil? && ps.posts.empty?
    end

    # 引数の並びの文面。1行に書いたものだけ
    def flat(params) = params.include?("\n") ? raise(GiveUp) : params.b

    def branches(bodies, flag, gone)
      cases = bodies.each_with_index.map { |b, i| [i + 1, b] }
      last = gone || cases.pop[1]
      return last if cases.empty?

      "if #{cases.map { |i, b| "#{flag}.equal?(#{i}); #{b}" }.join("; elsif ")}; else; #{last}; end"
    end

    # def の本体。rescue などが付いていれば begin で包む
    def bare_body(d)
      return "nil" if d.body.nil?

      t = one_line(inner(d.body))
      return t unless d.body.is_a?(Prism::BeginNode)

      t = t.sub(/;?\s*end\s*\z/n, "") if d.end_keyword_loc
      "begin; #{t}; end"
    end

    # 本体の1つが代入する名前を、ほかの本体が、メソッドの呼び出しとして読むか
    def clash?(ds)
      calls = ds.map { |d| descendants(d).filter_map { |n| n.name if n.is_a?(Prism::CallNode) && n.variable_call? } }
      ds.each_with_index.any? { |d, i| calls.each_with_index.any? { |c, j| i != j && (c & d.locals).any? } }
    end

    # 本体の置き場所が変わっても、同じに動くか
    def check(d, key)
      raise GiveUp if descendants(d).any? { |n| n.class.name.include?("ClassVariable") } && @dynamic.include?(d)
      return unless d.receiver.is_a?(Prism::ConstantReadNode)

      inner = @nodes.filter_map { |n| n.name if (n.is_a?(Prism::ConstantWriteNode) || SPACES.include?(n.class)) && enclosing(n, *SPACES) && path(n).take(key.path.size) == key.path }
      raise GiveUp if descendants(d).any? { |n| n.is_a?(Prism::ConstantReadNode) && inner.include?(n.name) }
    end

    # クラスやモジュールの値に extend されうるモジュールのメソッドか
    def extends?(key) = code.match?(/\bextend\b/n) && @nodes.grep(Prism::ModuleNode).any? { |n| path(n) == key.path }

    # まだどの def も動いていないときの動き。ds は m の def
    def missing(key, ds)
      m = key.name
      return core_method(key, ds) if core?(key)
      return "super" if above_in_program?(key, ds)
      return "false" if answered?(key) && ds.all? { |d| fits_two?(d) }
      return "init" if m == :initialize && !key.single && !key.path.empty? && @nodes.grep(Prism::ModuleNode).none? { |n| path(n) == key.path }
      return "super" if m == :new && built_in_new?(key)
      return object_method(key, ds) if Object.method_defined?(m) || Object.private_method_defined?(m) || (key.single && Class.method_defined?(m))
      raise GiveUp if m == :initialize || (key.single && busy_class_name?)

      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == m }
      who = if key.path.empty?
              raise GiveUp if calls.any? { |c| enclosing(c, *SPACES) || c.receiver }
              "main"
            elsif key.single then "#{@nodes.grep(Prism::ModuleNode).any? { |n| path(n) == key.path } ? "module" : "class"} \#{self.name}"
            elsif extends?(key) then "\#{%w[Class Module].include?(self.class.to_s) ? \"\#{self.class.to_s.downcase} \#{self}\" : \"an instance of \#{self.class}\"}"
            else "an instance of \#{self.class}"
            end
      call = "raise(NoMethodError, \"undefined method '#{m}' for #{who}\")"
      name = "raise(NameError, \"undefined local variable or method '#{m}' for #{who}\")"
      return call if calls.none?(&:variable_call?)
      return name if calls.all?(&:variable_call?)

      # 変数のような書き方の呼び出しだけが、引数を渡さない
      return "#{PREFIX}out_of_model(\"a call of a method that is not defined yet\")" if calls.any? { |c| !c.variable_call? && (arguments(c).empty? || arguments(c).any?(Prism::SplatNode)) }

      "raise_by(#{name}, #{call})"
    end

    # このファイルのふつうのクラスだけを継承するクラスの `def self.new` か。まだどの def も動いていなければ、組み込みの new を呼ぶ
    def built_in_new?(key)
      return false unless key.single && key.path.size == 1 && !key.single.is_a?(Prism::DefNode)

      line = [name = key.path[0]]
      loop do
        cs = @nodes.grep(Prism::ClassNode).select { |c| path(c) == [name] }
        up = cs.filter_map(&:superclass)[0]
        return false if cs.empty? || CORE_NAMES.include?(name) || up && !up.is_a?(Prism::ConstantReadNode)
        return true if up.nil? || up.name == :Object
        return false if line.include?(up.name)

        line << name = up.name
      end
    end

    # 引数2つで呼べるか
    def fits_two?(d) = (ps = d.parameters) && ps.posts.empty? && ps.keywords.empty? && ps.requireds.size <= 2 && (ps.rest || ps.requireds.size + ps.optionals.size >= 2)

    # 条件の中で開き直した、組み込みのクラスか
    def core?(key) = key.path.size == 1 && @cores&.include?(key.path[0])

    # 組み込みのクラスの m がまだ置き換わっていないときの動き。もとのメソッドに別名を付けて呼ぶ。もとからなければ NoMethodError
    def core_method(key, ds)
      k = Object.const_get(key.path[0])
      raise GiveUp if k.private_method_defined?(key.name) || ds.any? { |d| hidden?(d) } || @nodes.any? { |n| SPACES.include?(n.class) && path(n) == key.path && !@dynamic.include?(n) }
      return "alias" if k.method_defined?(key.name)
      raise GiveUp if ASKED.include?(key.name) || MissingPass::CONVERSIONS.include?(key.name) || code.match?(/\brespond_to\?/n)

      who = SPACE_CLASSES.include?(key.path[0]) ? "\#{self.is_a?(Class) ? \"class\" : \"module\"} \#{self.name}" : "an instance of \#{self.class}"
      "raise(NoMethodError, \"undefined method '#{key.name}' for #{who}\")"
    end

    # Object が持つ m と同じ動き
    def object_method(key, ds)
      raise GiveUp if key.single || key.path.empty? || ds.map { |d| only_required(d) }.uniq != [{ initialize_copy: 1, :== => 1, to_s: 0, inspect: 0 }[key.name]]
      raise GiveUp if @nodes.grep(Prism::ModuleNode).any? { |n| path(n) == key.path }

      case key.name
      when :initialize_copy then "self"
      when :== then ds.map { _1.parameters.slice }.uniq.size == 1 ? "self.equal?(#{ds[0].parameters.requireds[0].name})" : raise(GiveUp)
      else "Kernel.instance_method(:#{key.name}).bind_call(self)"
      end
    end

    # 継承するこのファイルのクラスか、include・extend したこのファイルのモジュールに、ds より前からいつもある def があるか
    def above_in_program?(key, ds)
      return false if key.path.size != 1

      seen = []
      name = key.path[0]
      found = false
      while name && !seen.include?(name)
        seen << name
        cs = @nodes.select { |n| SPACES.include?(n.class) && path(n) == [name] }
        from = cs.flat_map { |c| mixed(c, key).map { |m| [c, m] } }
        found ||= from.any? { |c, m| ready?(c, ds) && always_in?([m], key.name, false, ds) }
        found ||= seen.size > 1 && (always_in?([name], key.name, key.single, ds) || placed?(Key.new([name], key.single, key.name), ds))
        # 後から見えるようになるもの
        raise GiveUp if !found && (from.any? { |_, m| anywhere?([m], key.name) } || (seen.size > 1 && anywhere?([name], key.name)))
        up = cs.filter_map { |c| c.superclass if c.is_a?(Prism::ClassNode) }[0]
        raise GiveUp unless up.nil? || up.is_a?(Prism::ConstantReadNode)
        if up && CORE_NAMES.include?(up.name)
          # `class B < String` の def がまだないときは、組み込みのメソッドに進む
          k = Object.const_get(up.name) if %i[String Array Hash].include?(up.name)
          raise GiveUp if found || key.single || k.nil? || Object.method_defined?(key.name) || k.private_method_defined?(key.name)
          return k.method_defined?(key.name)
        end
        name = up&.name
      end
      found
    end

    def anywhere?(path, m) = @nodes.any? { |n| SPACES.include?(n.class) && path(n) == path && descendants(n).any? { |s| defines?(s, m) } }

    # 条件の中の def でも、ここで書き換えて、ds より前にいつも動く def を置くか
    def placed?(key, ds) = @groups.key?(key) && start(anchor(@groups[key][0])) < start(anchor(ds[0]))

    def ready?(c, ds) = still?(c) && start(c) < start(ds[0])

    # クラスの本体 c が混ぜるモジュールの名前。key の名前を持たない組み込みのモジュールは、混ぜても変わらない
    def mixed(c, key)
      body(c).select { |s| s.is_a?(Prism::CallNode) && %i[include extend prepend].include?(s.name) && s.receiver.nil? }.flat_map do |s|
        raise GiveUp if s.name == :prepend || !arguments(s).all? { |a| a.is_a?(Prism::ConstantReadNode) && (!CORE_NAMES.include?(a.name) || %i[Enumerable Comparable].include?(a.name) && !Object.const_get(a.name).method_defined?(key.name)) }

        (s.name == :extend) == key.single ? arguments(s).map(&:name) : []
      end
    end

    def always_in?(path, m, single, ds)
      @nodes.any? { |c| SPACES.include?(c.class) && path(c) == path && ready?(c, ds) && body(c).any? { |s| defines?(s, m) && (s.is_a?(Prism::DefNode) && !s.receiver.nil?) == single } }
    end

    def defines?(s, m)
      case s
      when Prism::DefNode then s.name == m
      when Prism::AliasMethodNode then s.new_name.respond_to?(:unescaped) && s.new_name.unescaped == m.to_s
      when Prism::CallNode
        return arguments(s)[0].respond_to?(:unescaped) && arguments(s)[0].unescaped == m.to_s if s.name == :alias_method

        made = { attr_reader: [""], attr_accessor: ["", "="], attr_writer: ["="] }[s.name] || []
        arguments(s).any? { |a| a.respond_to?(:unescaped) && made.any? { a.unescaped + _1 == m.to_s } }
      end
    end

    # --- 文面 ---

    # @before の定義を、その文の前に置く
    def place
      @first.each do |n, t|
        old = @edits[n]
        if still?(n) then @before[n] << -> { t }
        else @edits[n] = -> { "(#{t}; #{instance_exec(&old)})" }
        end
      end
      @before.each do |at, parts|
        old = @edits[at]
        @edits[at] = lambda do
          t = "#{parts.map { instance_exec(&_1) }.join("; ")}; ".b + (old ? instance_exec(&old) : inner(at)).b
          t + "\n" * [at.slice.b.count("\n") - t.count("\n"), 0].max
        end
      end
    end
  end
end
