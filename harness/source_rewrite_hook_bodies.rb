# frozen_string_literal: true

require_relative "source_rewrite_eval_bodies"

module SourceRewrite
  # モジュールやクラスのフックの本体を、フックが動くところの文にする（docs/decisions/2026-12-25-packed-procs.md）。
  #
  #   module M                                    module M; end
  #     def self.included(base)                   class C
  #       base.extend(Enumerable)                   include M; extend Enumerable; def f = 1
  #       base.class_eval { def f = 1 }           end
  #     end
  #   end
  #   class C; include M; end
  #
  # フックが動くところが、文面から全部わかるものに限る。harness/ast.rb がそのまま読めるフックは、書き換えない。
  class HookBodyPass < Pass
    include EvalBodies

    HOOKS = { included: :include, extended: :extend, prepended: :prepend, append_features: :include, extend_object: :extend, prepend_features: :prepend, inherited: nil }.freeze
    FEATURES = %i[append_features extend_object prepend_features].freeze
    # クラスを受け手にしない書き方と同じもの
    BARE = %i[include extend prepend attr_reader attr_writer attr_accessor define_method define_singleton_method class_eval module_eval class_exec module_exec alias_method
              private public protected private_class_method public_class_method undef_method remove_method private_constant].freeze
    # 中の self が、書いた場所の self と同じブロック
    PLAIN = %i[each each_with_index each_pair each_with_object map flat_map select reject times upto downto tap then loop filter_map any? all? to_h each_key each_value].freeze
    # トップレベルのメソッドの呼び出しで、self によらないもの
    KERNEL = %i[p puts print raise format sprintf Array Integer Float String loop lambda proc require rand].freeze
    # フックがあるかや、だれがモジュールを含むかを見せるもの
    SHOWN = /\b(?:const_set|remove_const|singleton_methods|singleton_method|remove_method|undef_method|autoload|const_missing)\b|:(?:included|extended|prepended|inherited|append_features|extend_object|prepend_features)\b/n

    HOOK_DEF = /\bdef self\.(?:#{HOOKS.keys.join("|")})\b/n

    def run
      return unchanged if !code.match?(HOOK_DEF) || code.match?(HIDDEN) || code.match?(SHOWN)
      return unchanged if @nodes.grep(Prism::DefNode).any? { |n| (BARE.include?(n.name) || KERNEL.include?(n.name) || %i[const_get const_defined? instance_variable_set instance_variable_get].include?(n.name)) }

      lines = @src.count("\n")
      done = 0
      while (d = @nodes.grep(Prism::DefNode).select { |n| hook?(n) }[done])
        out = begin
          @edits.clear
          replaced(d)
        rescue GiveUp
          nil
        end
        if out && out.count("\n") == lines && (r = Prism.parse(out.dup.force_encoding(@enc))).success?
          reload(out, r.value)
        else
          done += 1
        end
      end
      unchanged
    end

    private

    def unchanged = @src.dup.force_encoding(@enc)

    def reload(out, root)
      initialize(out.dup.force_encoding(@enc), root, @counter)
      @code = @spaces = nil
    end

    def hook?(n) = n.is_a?(Prism::DefNode) && HOOKS.key?(n.name) && n.receiver.is_a?(Prism::SelfNode)

    def replaced(d)
      m = @parent[@parent[d]]
      raise GiveUp unless space?(m) && (d.name == :inherited) == m.is_a?(Prism::ClassNode) && still_body?(m)
      raise GiveUp if d.body.nil? || !d.body.is_a?(Prism::StatementsNode) || heredocs_in?(d)
      raise GiveUp unless @nodes.grep(Prism::DefNode).count { |x| x.name == d.name && x.receiver && enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.then { full(_1) == full(m) } } == 1

      ps = d.parameters
      raise GiveUp unless ps && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) && ps.compact_child_nodes.size == 1
      base = ps.requireds[0].name
      raise GiveUp if native?(d, base) && !core_site?(m, d)

      raise GiveUp if descendants(d.body).any? { |n| (n.is_a?(Prism::ReturnNode) || n.is_a?(Prism::YieldNode)) && exits?(n, d) || n.is_a?(Prism::ClassVariableReadNode) || n.is_a?(Prism::ClassVariableWriteNode) || (n.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && n.name == base) }
      # 文字列の中でも include や継承をしているかもしれない
      raise GiveUp if named_in_text?(@root, [m.constant_path.slice.split("::").last])
      locals = descendants(d).select { |n| n.class.name.include?("::LocalVariable") && home(n).equal?(d) }.map(&:name).uniq
      raise GiveUp if named_in_text?(d.body, locals)

      sites = d.name == :inherited ? subclasses(m) : mixes(m, d)
      spliced = sites.map { |s| [s, body_text(d, base, m, s)] }
      out = @src.dup
      ([[d, nil]] + spliced).sort_by { |s, _| -spot(s, d) }.each do |s, t|
        if s.equal?(d) then out[d.location.start_offset, d.location.length] = blank(d)
        elsif d.name == :inherited then out.insert(spot(s, d), "; #{t}; ".b)
        else out[s.location.start_offset, s.location.length] = site_text(s, d, t) + blank(s)
        end
      end
      out
    end

    def full(k) = (up = enclosing(k, Prism::ClassNode, Prism::ModuleNode)) ? "#{full(up)}::#{k.constant_path.slice}" : k.constant_path.slice.delete_prefix("::")

    # クラス・モジュールの本体だけをたどって、トップレベルに着くか
    def still_body?(k)
      up = @parent[@parent[k]]
      up.is_a?(Prism::ProgramNode) || (space?(up) && @parent[k].is_a?(Prism::StatementsNode) && still_body?(up))
    end

    # harness/ast.rb と HookPass がそのまま読めるフックか
    def native?(d, base)
      return false if FEATURES.include?(d.name)

      locals = descendants(d.body).any? { |n| n.class.name.match?(/LocalVariable\w*WriteNode/) && frame(n).equal?(d) }
      evals = 0
      plain = d.body.body.all? do |s|
        next false if descendants(s).any? { |n| n.is_a?(Prism::CallNode) && n.name == :extend && !readable?(n) }
        next false if descendants(s).any? { |n| n.is_a?(Prism::CallNode) && on_base?(n, base) && !readable?(n) }

        evals += 1 if descendants(s).any? { |n| n.is_a?(Prism::CallNode) && on_base?(n, base) && BARE.include?(n.name) }
        descendants(s).none? { |n| n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && !(on_base?(n, base) && n.equal?(s)) }
      end
      plain && !(locals && evals.positive?)
    end

    # 組み込みのクラスに入れるところがあるか。組み込みのクラスの中では、harness/ast.rb も HookPass もフックを読まない
    def core_site?(m, d)
      d.name != :inherited && mixes(m, d).any? do |s|
        k = s.receiver.is_a?(Prism::ConstantReadNode) ? s.receiver : @parent[@parent[s]]
        k.respond_to?(:name) && CORE_NAMES.include?(k.name)
      end
    end

    def on_base?(n, base) = n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name == base

    def on_base_value?(v, base) = v.is_a?(Prism::LocalVariableReadNode) && v.name == base

    def readable?(n)
      case n.name
      when :extend, :include, :prepend then arguments(n).all? { |a| a.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(a.name) }
      when :class_eval, :module_eval then n.block.is_a?(Prism::BlockNode) && n.block.parameters.nil? && n.block.locals.empty? && @parent[@parent[n]].is_a?(Prism::DefNode)
      when :attr_reader, :attr_writer, :attr_accessor then true
      else !(BARE + %i[send __send__ public_send instance_variable_set instance_variable_get instance_variable_defined? instance_eval instance_exec class_variable_set class_variable_get const_set]).include?(n.name)
      end
    end

    # --- フックが動くところ ---

    # K を継承するクラスの、最初の本体
    def subclasses(k)
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Class }

      out = []
      names = [full(k)]
      seen = {}
      @nodes.select { |n| space?(n) }.sort_by { _1.location.start_offset }.each do |c|
        name = full(c)
        next if seen[name]

        seen[name] = true
        next unless c.is_a?(Prism::ClassNode) && c.superclass

        up = constant_name(c.superclass) || raise(GiveUp)
        unless names.include?(resolved(up, c))
          raise GiveUp unless known_class?(resolved(up, c))

          next
        end
        raise GiveUp unless still_body?(c) && c.location.start_offset > k.location.start_offset

        names << name
        out << c
      end
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :inherited }
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| n.name == :inherited && enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.then { !_1.equal?(k) } }

      # フックの def より前に継承したもの
      out.each { |c| raise GiveUp if c.location.start_offset > k.location.start_offset && c.location.start_offset < k.location.end_offset }
      out
    end

    # 名前から、K でも K の下のクラスでもないとわかるか。`AliasP = P` のような定数は、K かもしれない
    def known_class?(name)
      return true if @nodes.grep(Prism::ClassNode).any? { |c| full(c) == name }

      writes = @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name.to_s == name.split("::").last }
      return Object.const_defined?(name) if writes.empty?

      writes.all? { |w| w.value.is_a?(Prism::CallNode) && %i[new define].include?(w.value.name) && w.value.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(w.value.receiver.name) }
    end

    # `include M`・`K.include(M)`
    def mixes(m, d)
      word = HOOKS[d.name]
      path = full(m)
      out = []
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).each do |n|
        next unless n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)
        next if (@parent[n].is_a?(Prism::ConstantPathNode) && @parent[n].parent.equal?(n)) || (space?(@parent[n]) && @parent[n].constant_path.equal?(n))
        next if n.is_a?(Prism::ConstantReadNode) && n.name != m.constant_path.slice.split("::").last.to_sym
        next unless (name = constant_name(n)) && resolved(name, n) == path

        up = @parent[n]
        if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
          raise GiveUp if HOOKS.key?(up.name)

          next
        end

        c = @parent[up]
        raise GiveUp unless up.is_a?(Prism::ArgumentsNode) && c.is_a?(Prism::CallNode)
        next if %i[p puts include? is_a? kind_of? === == equal? <= <].include?(c.name) || (%i[include extend prepend].include?(c.name) && c.name != word)
        # 動かなかった所かもしれないもの
        raise GiveUp unless site?(c, word) && c.location.start_offset > d.location.end_offset

        out << c
      end
      # `extend self` は、フックを動かす
      raise GiveUp if word == :extend && descendants(m).any? { |n| n.is_a?(Prism::CallNode) && n.name == :extend && arguments(n).any?(Prism::SelfNode) }
      out
    end

    def site?(c, word)
      as = arguments(c)
      sent = %i[send public_send __send__].include?(c.name) && as[0].is_a?(Prism::SymbolNode) && as[0].unescaped.to_sym == word && as.size == 2
      return false unless c.block.nil? && !c.safe_navigation? && @parent[c].is_a?(Prism::StatementsNode) && (sent || c.name == word && as.size == 1)

      up = @parent[@parent[c]]
      return space?(up) && still_body?(up) if c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)

      up.is_a?(Prism::ProgramNode) && c.receiver.is_a?(Prism::ConstantReadNode) && !kind_of(c.receiver.name).nil?
    end

    def spot(s, d)
      return s.location.start_offset if s.equal?(d) || d.name != :inherited

      (s.inheritance_operator_loc ? s.superclass.location : s.constant_path.location).end_offset
    end

    def site_text(s, d, t)
      word = HOOKS[d.name]
      mix = FEATURES.include?(d.name) ? "" : "#{word} #{arguments(s).last.slice}; "
      t = "#{mix}#{t}".b
      s.receiver.is_a?(Prism::ConstantReadNode) ? "#{kind_of(s.receiver.name)} #{s.receiver.name}; ".b + t + "; end" : t
    end

    # --- 本体 ---

    def constant_name(n)
      case n
      when Prism::ConstantReadNode then n.name.to_s
      when Prism::ConstantPathNode then n.parent.nil? ? "::#{n.name}" : constant_name(n.parent)&.then { "#{_1}::#{n.name}" }
      end
    end

    def spaces_by_path = @nodes.select { space?(_1) }.map { full(_1) } | @nodes.grep(Prism::ConstantWriteNode).map { |w| (up = enclosing(w, Prism::ClassNode, Prism::ModuleNode)) ? "#{full(up)}::#{w.name}" : w.name.to_s }

    # 名前 name を n のところで読むと指すもの。このファイルのものでなければ、そのままの名前
    def resolved(name, n)
      return name.delete_prefix("::") if name.start_with?("::")

      first, rest = name.split("::", 2)
      all = spaces_by_path
      k = n
      # クラスの名前と上のクラスは、外側で読む
      k = @parent[k] while @parent[k].is_a?(Prism::ConstantPathNode)
      k = @parent[k] if space?(@parent[k]) && !k.is_a?(Prism::StatementsNode)
      while (k = enclosing(k, Prism::ClassNode, Prism::ModuleNode))
        return [full(k), first, rest].compact.join("::") if all.include?("#{full(k)}::#{first}")
      end
      name
    end

    # サイト s に置く本体
    def body_text(d, base, m, s)
      kept = @edits
      @edits = Edits.new
      target = d.name == :inherited ? s : (s.receiver.is_a?(Prism::ConstantReadNode) ? nil : @parent[@parent[s]])
      k = target ? target.constant_path.slice.split("::").last : s.receiver.name.to_s
      # 中のブロックだけの変数が、置く先のクラスの本体の変数と重なると、同じ変数になる
      raise GiveUp if target&.locals&.intersect?(descendants(d.body).grep(Prism::BlockNode).flat_map(&:locals))

      mark = temp
      supers = 0
      stmts = d.body.body
      descendants(d.body).each do |n|
        case n
        when Prism::SuperNode, Prism::ForwardingSuperNode
          next if enclosing(n, Prism::DefNode) != d && !enclosing(n, Prism::DefNode).equal?(d)
          raise GiveUp unless stmts.include?(n)
          # 渡すものが base と違うと、例外になるか、引数の式が動く
          raise GiveUp if n.is_a?(Prism::SuperNode) && !(arguments(n).size == 1 && on_base_value?(arguments(n)[0], base) && n.block.nil?)

          supers += 1
          @edits[n] = -> { FEATURES.include?(d.name) ? "#{HOOKS[d.name]} #{arguments(s).last.slice}" : "nil" }
        when Prism::ConstantReadNode, Prism::ConstantPathNode
          next if @parent[n].is_a?(Prism::ConstantPathNode) || defined_inside?(n, d) || (space?(@parent[n]) && @parent[n].constant_path.equal?(n))

          name = constant_name(n) or raise GiveUp
          to = resolved(name, n)
          at = target ? resolved(name, target.body || target) : name.delete_prefix("::")
          at = resolved(name, s) unless d.name == :inherited || target.nil?
          first = to.split("::").first
          shadowed = spaces_by_path.any? { |q| q.end_with?("::#{first}") }
          raise GiveUp if shadowed && to == first && m.body && descendants(m.body).any? { |c| c.is_a?(Prism::CallNode) && %i[include prepend].include?(c.name) && @parent[@parent[c]].equal?(m) }
          # 同じ名前の定数が、クラスの中や上のクラスにもあるかもしれない
          @edits[n] = -> { shadowed ? "::#{to}" : to } if to != at || (shadowed && to == first)
        when Prism::ConstantWriteNode then raise GiveUp unless defined_inside?(n, d)
        when Prism::SelfNode then @edits[n] = -> { full(m) } if module_self?(n, d)
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableTargetNode
          raise GiveUp if module_self?(n, d)
        when Prism::CallNode then call(n, d, base, m, k)
        end
        next unless n.class.name.include?("::LocalVariable") && home(n).equal?(d)

        raise GiveUp if !n.respond_to?(:name) || @parent[n].is_a?(Prism::ImplicitNode) || enclosing(n, Prism::MatchWriteNode, Prism::DefinedNode)
        if n.name == base then @edits[n] ||= -> { frame(n).equal?(d) ? "self" : k }
        else @edits[n] = -> { "#{mark}_#{n.name}".b + render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes) }
        end
      end
      raise GiveUp if FEATURES.include?(d.name) && supers != 1

      one_line(stmts.map { |x| inner_or_text(x) }.join("\n").b.dup.force_encoding(@enc)).sub(/[;\s]+\z/n, "")
    ensure
      @edits = kept
    end

    def inner_or_text(x) = text(x)

    def home(x)
      up = frame(x)
      x.depth.times { up = frame(up) }
      up
    end

    # フックの中で開いた、別のクラスの中か
    def defined_inside?(n, d) = enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.then { _1.location.start_offset > d.location.start_offset }

    # n の self が、フックを書いたモジュールか
    def module_self?(n, d)
      up = frame(n)
      until up.equal?(d)
        return false unless up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode)

        c = @parent[up]
        return false if c.is_a?(Prism::CallNode) && (NAMES + %i[instance_eval instance_exec define_method define_singleton_method send]).include?(c.name)
        raise GiveUp unless c.is_a?(Prism::LambdaNode) || up.is_a?(Prism::LambdaNode) || PLAIN.include?(c.name) || %i[proc lambda].include?(c.name)

        up = frame(up)
      end
      true
    end

    def call(n, d, base, m, k)
      as = arguments(n)
      if on_base?(n, base) && home(n.receiver).equal?(d)
        # クラスの値に聞く形は ReflectionPass が読む。self に聞く形は読めない
        raise GiveUp if n.name == :instance_variable_defined?

        plain = module_self?(n, d)
        from = (n.message_loc || raise(GiveUp)).start_offset
        return unless plain

        if %i[send public_send __send__].include?(n.name) && as[0].is_a?(Prism::SymbolNode) && BARE.include?(as[0].unescaped.to_sym)
          rest = as.drop(1)
          to = n.arguments.location.end_offset
          @edits[n] = -> { "#{as[0].unescaped}(".b + rest.map { text(_1) }.join(", ").b + ")" + (n.block ? " ".b + text(n.block) : "") }
          raise GiveUp if to.nil?
        elsif own_ivar(n)
          @edits[n] = -> { own_ivar(n) }
        elsif %i[instance_eval instance_exec].include?(n.name) && class_block?(n)
          # 中に def や定数がなければ、クラスの本体の文と同じに動く
          @edits[n] = -> { "class_eval #{text(n.block)}" }
        elsif BARE.include?(n.name)
          @edits[n] = -> { render(from, n.location.end_offset, [n.arguments, n.block].compact) }
        end
      elsif n.receiver.nil? && module_self?(n, d)
        if n.name == :const_get && as.size == 1 && as[0].is_a?(Prism::SymbolNode)
          raise GiveUp unless spaces_by_path.include?("#{full(m)}::#{as[0].unescaped}")

          @edits[n] = -> { "#{full(m)}::#{as[0].unescaped}" }
        elsif n.name == :const_defined? && as.size == 1 && as[0].is_a?(Prism::SymbolNode)
          raise GiveUp unless @parent[n].is_a?(Prism::IfNode) && @parent[n].predicate.equal?(n) && @parent[n].subsequent.nil? && @parent[@parent[n]].equal?(d.body)

          i = @parent[n]
          here = spaces_by_path.include?("#{full(m)}::#{as[0].unescaped}")
          raise GiveUp if !here && Object.const_defined?(as[0].unescaped) || !here && spaces_by_path.include?(as[0].unescaped)
          @edits[i] = -> { here ? text(i.statements) : "nil" }
        elsif singleton_def?(m, n.name)
          @edits[n] = -> { "#{full(m)}.".b + inner(n) }
        elsif top_function?(n.name) then nil
        elsif !KERNEL.include?(n.name) || method_names.include?(n.name)
          raise GiveUp
        end
      end
      k
    end

    # 引数のない instance_exec のブロックで、def も定数の代入も、中のブロックもないもの
    def class_block?(n)
      b = n.block
      n.arguments.nil? && b.is_a?(Prism::BlockNode) && b.parameters.nil? && b.body.is_a?(Prism::StatementsNode) && b.body.body.all? { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.block.nil? && %i[alias_method private public].include?(s.name) && arguments(s).all?(Prism::SymbolNode) }
    end

    # self を使わない、トップレベルだけにある def か
    def top_function?(name)
      ds = @nodes.grep(Prism::DefNode).select { |x| x.name == name }
      ds.size == 1 && @parent[@parent[ds[0]]].is_a?(Prism::ProgramNode) && ds[0].receiver.nil? && method_names.count(name) == 1 && descendants(ds[0]).none? do |x|
        x.is_a?(Prism::SelfNode) || x.class.name.include?("::InstanceVariable") || (x.is_a?(Prism::CallNode) && x.receiver.nil? && !KERNEL.include?(x.name))
      end
    end

    def singleton_def?(m, name) = @nodes.grep(Prism::DefNode).any? { |x| x.name == name && x.receiver.is_a?(Prism::SelfNode) && enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.then { full(_1) == full(m) } }
  end

  # harness/ast.rb がそのまま読めるフックも書き下す。ほかの書き換えがフックのあるファイルを断って読めないときに、harness/ast.rb の
  # read_each_way が使う（PASSES には並べない）
  class HookWritePass < HookBodyPass
    private

    def native?(*) = false
  end
end
