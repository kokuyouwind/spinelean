# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # クラス変数 `@@x` を、グローバル変数にする（docs/decisions/2026-12-25-class-statements.md）。
  # 継承と include でつながったクラスは同じ変数を使い、つながりのないクラスの同じ名前は別の変数にする。
  # 読む前に必ず値が入るとは文面から言えないときは、値を入れたことを覚える変数を足し、入る前に読めば NameError にする。
  #
  #   class C; def self.f = @@x; def self.g = @@x = 1; end
  #   class C; def self.f = ($__sr_2 ? $__sr_1_x : raise(NameError, "uninitialized class variable @@x in C")); def self.g = ($__sr_1_x = 1; $__sr_2 = true; $__sr_1_x); end
  #
  # 1つのクラスの中だけで使い、本体のはじめに書いた値を入れるものは、StatementPass が読む。
  class ClassVariablePass < Pass
    include MethodTable

    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze
    USES = [Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableTargetNode, Prism::ClassVariableOperatorWriteNode,
            Prism::ClassVariableOrWriteNode, Prism::ClassVariableAndWriteNode].freeze
    # クラス変数を、名前の値で読み書きするもの
    BY_NAME = %i[class_variable_get class_variable_set class_variable_defined?].freeze
    LISTING = %i[class_variables remove_class_variable].freeze
    # どのクラスからも見えるもの
    EVERYWHERE = %i[Object Kernel BasicObject].freeze
    # 上のクラスとモジュールを決めるもの。names は、書いた順
    Space = Struct.new(:path, :nodes, :above)
    # 1つの変数。uses はそれを使うところ、sure は、読む前に必ず値が入るか
    Variable = Struct.new(:name, :uses, :sure)

    private

    def plan
      uses = @nodes.select { |n| USES.include?(n.class) || by_name?(n) }
      return if uses.empty? || frozen_or_copied?(uses) || @nodes.of(Prism::CallNode, Prism::StringNode).any? { |n| n.is_a?(Prism::CallNode) && (LISTING.include?(n.name) || BY_NAME.include?(n.name) && !by_name?(n)) || n.is_a?(Prism::StringNode) && n.unescaped.b.include?("@@") && !uses.include?(@parent[@parent[n]]) }
      # モジュールの `M.method(:f)` の NameError の文面は、M がクラス変数を持つかどうかで変わる
      return if @nodes.grep(Prism::CallNode).any? { |n| %i[method public_method singleton_method].include?(n.name) && n.receiver.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ModuleNode).any? { |m| m.name == n.receiver.name } }
      return if error_parts_read? || code.match?(/:(?:class_variable|remove_class)/n)

      uses.group_by { named(_1) }.each do |_, us|
        kept = @edits.dup
        groups(us).each { |g| change(Variable.new(named(us[0]), g, sure?(g))) } unless simple?(us)
      rescue GiveUp
        @edits = kept
      end
    end

    # `K.class_variable_get(:@@x)` のように、名前とクラスが文面から決まるもの
    def by_name?(n)
      return false unless n.is_a?(Prism::CallNode) && BY_NAME.include?(n.name) && n.block.nil? && !n.safe_navigation?

      as = n.arguments&.arguments || []
      return false unless as.size == (n.name == :class_variable_set ? 2 : 1) && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.match?(/\A@@[A-Za-z_]\w*\z/) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      return true if n.receiver.is_a?(Prism::ConstantReadNode)

      # クラスのメソッドか本体の self。下のクラスから呼ばれても、同じ変数か、断る形になる
      (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && !owner(n).nil? && class_self?(n)
    end

    def class_self?(n)
      d = enclosing(n, Prism::DefNode, Prism::SingletonClassNode, *SPACES)
      return true if SPACES.include?(d.class)

      d.is_a?(Prism::DefNode) && (d.receiver.is_a?(Prism::SelfNode) || enclosing(d, Prism::SingletonClassNode, *SPACES).is_a?(Prism::SingletonClassNode))
    end

    def named(n) = n.is_a?(Prism::CallNode) ? n.arguments.arguments[0].unescaped.to_sym : n.name

    # n が使う変数を探し始めるクラスの path
    def home(n)
      return path(owner(n)) unless n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode)

      resolve(n.receiver)
    end

    # StatementPass（source_rewrite.rb の class_variables）が読む形か
    def simple?(us)
      return false if us.any?(Prism::CallNode)

      owners = us.map { owner(_1) }.uniq(&:__id__)
      return false unless owners.size == 1 && owners[0] && @parent[@parent[owners[0]]].is_a?(Prism::ProgramNode)

      body = us.select { |n| @parent[@parent[n]].equal?(owners[0]) }
      body.size == 1 && body[0].is_a?(Prism::ClassVariableWriteNode) && constant?(body[0].value) && us.all? { |n| n.equal?(body[0]) || enclosing(n, Prism::DefNode) } &&
        us.none? { enclosing(_1, Prism::DefinedNode) } && !@src.gsub("\".freeze", "\"").include?("freeze")
    end

    # クラスを凍結すると代入が FrozenError になり、写したクラスは別の変数を持つ
    def frozen_or_copied?(uses)
      names = uses.map { |n| n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) ? n.receiver.name : owner(n)&.then { _1.constant_path.slice.split("::").last.to_sym } }.uniq
      handed = @nodes.grep(Prism::ConstantReadNode).any? { |n| names.include?(n.name) && !(@parent[n].is_a?(Prism::CallNode) && @parent[n].receiver.equal?(n)) && SPACES.none? { |k| @parent[n].is_a?(k) } }
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode) && %i[freeze dup clone].include?(n.name)

        r = n.receiver
        r.nil? || r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) && names.include?(r.name) || handed && !constant?(r) && !r.is_a?(Prism::InterpolatedStringNode)
      end
    end

    # @@x を書いた場所を囲む、クラスかモジュール（`class << self` は飛ばす）
    def owner(n) = enclosing(n, *SPACES)

    def path(c)
      names = c.constant_path.slice.split("::").map(&:to_sym)
      raise GiveUp if names[0] == :"" && names.size > 2

      return names.drop(1) if names[0] == :""

      up = owner(c)
      up ? path(up) + names : names
    end

    # 同じ変数を使うところの集まり
    def groups(us)
      raise GiveUp if us.any? { |n| owner(n).nil? && !n.is_a?(Prism::CallNode) }

      by = us.group_by { home(_1) }
      raise GiveUp if by.keys.any? { |p| p.size == 1 && EVERYWHERE.include?(p[0]) }
      return [us] if by.size == 1

      above = by.keys.to_h { |p| [p, ancestors(p)] }
      tops = by.keys.select { |p| above[p].none? { by.key?(_1) } }
      found = by.keys.to_h { |p| [p, tops.select { |t| t == p || above[p].include?(t) }] }
      raise GiveUp if found.values.any? { _1.size != 1 }

      tops.map do |t|
        members = by.keys.select { found[_1] == [t] }
        g = members.flat_map { by[_1] }.sort_by { start(_1) }
        # いちばん上のクラスで先に値が入っていなければ、下のクラスが自分の変数を作る
        raise GiveUp if members.size > 1 && !first_above?(by[t], members - [t])
        g
      end
    end

    # 上のクラスの本体の代入が、下のクラスのどの文よりも先に動くか
    def first_above?(us, below)
      w = us.find { |n| body_write(n) } or return false
      @nodes.none? { |c| SPACES.include?(c.class) && below.include?(path(c)) && start(c) < start(w) }
    end

    # いつも動くクラスの本体に直接書いた代入（`@@a, @@b = 1, 2` も）の文。なければ nil
    def body_write(n)
      return nil unless [Prism::ClassVariableWriteNode, Prism::ClassVariableOrWriteNode, Prism::ClassVariableTargetNode].include?(n.class)

      n = @parent[n] while n.is_a?(Prism::ClassVariableTargetNode) || n.is_a?(Prism::SplatNode)
      c = @parent[@parent[n]]
      n if !n.is_a?(Prism::MultiTargetNode) && n.respond_to?(:value) && SPACES.include?(c.class) && @parent[n].is_a?(Prism::StatementsNode) && always?(c)
    end

    def always?(c)
      up = @parent[@parent[c]]
      up.is_a?(Prism::ProgramNode) || @parent[c].is_a?(Prism::StatementsNode) && SPACES.include?(up.class) && always?(up)
    end

    # p の上のクラスと、混ぜたモジュールの path。文面から決まらなければ断る
    def ancestors(p, seen = [])
      return [] if seen.include?(p)

      cs = @nodes.select { |n| SPACES.include?(n.class) && path(n) == p }
      ups = cs.flat_map do |c|
        sup = c.superclass if c.is_a?(Prism::ClassNode)
        [(resolve(sup) if sup), *mixed(c)].compact
      end.uniq
      raise GiveUp if ups.any? { |u| u.size == 1 && EVERYWHERE.include?(u[0]) && u[0] != :Object }

      ups.flat_map { |u| [u, *ancestors(u, seen + [p])] }.uniq
    end

    # クラスの本体の include・prepend。ほかの書き方で混ぜるファイルは断る
    def mixed(c)
      unless @mixing_checked
        raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[include prepend].include?(n.name) && !(n.receiver.nil? && SPACES.include?(@parent[@parent[n]].class)) && !(n.receiver && !n.receiver.is_a?(Prism::ConstantReadNode) && !n.receiver.is_a?(Prism::SelfNode) && n.name == :include) } ||
                        code.match?(/\b(?:append_features|prepend_features)\b|:(?:include|prepend)\b|Class\.new\(/n)
        @mixing_checked = true
      end
      body = c.body.is_a?(Prism::StatementsNode) ? c.body.body : (raise GiveUp if c.body; [])
      body.select { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[include prepend].include?(s.name) }.flat_map { |s| (s.arguments&.arguments || []).map { resolve(_1) } }
    end

    # 定数の式 k が、書いてあるところで指すクラスの path
    def resolve(k)
      raise GiveUp unless k.is_a?(Prism::ConstantReadNode) || k.is_a?(Prism::ConstantPathNode)

      names = k.slice.split("::").map(&:to_sym)
      if names[0] == :""
        names.shift
        scopes = [[]]
      end
      scopes ||= [*lexical(k), []]
      known = (@known ||= @nodes.select { SPACES.include?(_1.class) }.map { path(_1) }.uniq)
      # 1つ目の名前が見つかったところで決まる。その中に続きの名前がなくても、外側は探さない
      at = scopes.find { known.include?(_1 + [names[0]]) }
      raise GiveUp unless settled?(names[0], scopes.take_while { _1 != at })
      raise GiveUp if at && scopes.drop(scopes.index(at) + 1).any? { known.include?(_1 + [names[0]]) } && !opened_before?(at + [names[0]], k)
      return at + names if at && known.include?(at + names)
      raise GiveUp unless at.nil? && CORE_NAMES.include?(names[0]) && @nodes.grep(Prism::ConstantWriteNode).none? { |n| n.name == names[0] }
      names
    end

    # 内側の scopes に、クラスの書き方でなく代入で入れた、同じ名前の定数がないか
    def settled?(name, scopes) = @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == name && scopes.include?((c = owner(w)) ? path(c) : []) }

    # クラス p を、いつも、k より前に開くか。後で開くなら、それまでは外側の同じ名前のものが見つかる
    def opened_before?(p, k) = @nodes.any? { |c| SPACES.include?(c.class) && start(c) < start(k) && path(c) == p && always?(c) }

    # k を囲むクラスとモジュールの path。内側から。`class ::A` の中でも、外側のクラスの定数は見える
    def lexical(k)
      out = []
      child = k
      while (up = @parent[child])
        out << path(up) if SPACES.include?(up.class) && up.body.equal?(child)
        child = up
      end
      out
    end

    def start(n) = n.location.start_offset

    # はじめに使うのが、いつも動く本体の代入で、その前と、値を計算する間に、このファイルのメソッドが動かないか
    def sure?(us)
      w = us.sort_by { start(_1) }.filter_map { |n| body_write(n) }.first
      return false if w.nil? || us.any? { |n| start(n) < start(w) && enclosing(n, Prism::DefNode).nil? }
      # 右辺で、入れる前の値を読む
      return false if descendants(w.value).any? { |x| us.any? { _1.equal?(x) } }
      return false if hooks? || !calm?(w.value)

      c = @parent[@parent[w]]
      # 前に書いた def の中で読むなら、前の文が呼ばないこと
      before = us.select { |n| start(n) < start(w) }
      return true if before.empty?

      before.all? { |n| !n.is_a?(Prism::CallNode) && owner(n).equal?(c) } && @parent[w].body.take_while { !_1.equal?(w) }.all? { |s| quiet?(s) || s.class.name.match?(/ClassVariable\w*WriteNode/) && calm?(s.value) }
    end

    # このファイルのメソッドを呼ばない式か
    def calm?(n)
      made = method_names
      descendants(n).none? do |x|
        next true if x.is_a?(Prism::YieldNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode)

        x.is_a?(Prism::CallNode) && (made.include?(x.name) || x.name == :new && made.include?(:initialize) && !(x.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(x.receiver.name)))
      end
    end

    # --- 書き換え ---

    def change(v)
      g = "$#{temp}_#{v.name.to_s.delete_prefix("@@")}"
      f = "$#{temp}" unless v.sure
      raise GiveUp unless v.name.to_s.ascii_only?

      v.uses.each do |n|
        d = enclosing(n, Prism::DefinedNode)
        next defined(d, n, f) if d

        case n
        when Prism::ClassVariableReadNode
          raise GiveUp if f && split_order?(n)

          @edits[n] = -> { f ? "(#{f} ? #{g} : #{unset(n)})" : g }
        when Prism::CallNode then @edits[n] = -> { call(n, g, f) }
        when Prism::ClassVariableTargetNode
          filled(n, f) if f
          @edits[n] = -> { g }
        when Prism::ClassVariableWriteNode, Prism::ClassVariableOrWriteNode
          @edits[n] = -> { f ? set(n, g, f) : renamed(n, g) }
        else
          op = n.is_a?(Prism::ClassVariableAndWriteNode) ? "&&" : n.binary_operator
          @edits[n] = -> { f ? "#{g} = (#{f} ? #{g} : #{unset(n)}) #{op} (#{text(n.value)})".then { |t| @parent[n].is_a?(Prism::StatementsNode) ? t : "(#{t})" } : renamed(n, g) }
        end
      end
    end

    # `f(*a, **h, &@@x)` の `@@x` か。`&` の後が変数だけでないと、CRuby は `*a` と `**h` を先に写すので、to_proc が中身を変えると結果が違う
    def split_order?(n)
      @parent[n].is_a?(Prism::BlockArgumentNode) && @parent[@parent[n]].arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
    end

    # 多重代入の後で、値が入ったことを覚える。途中で例外が起きうる左辺（`x[0]`・`o.x`）が一緒にあるものは断る
    def filled(n, f)
      m = n
      m = @parent[m] while [Prism::ClassVariableTargetNode, Prism::SplatNode, Prism::MultiTargetNode].include?(m.class)
      raise GiveUp unless m.is_a?(Prism::MultiWriteNode) && [*m.lefts, *m.rest, *m.rights].flat_map { descendants(_1) }.all? { |t| t.class.name.match?(/VariableTargetNode|SplatNode|MultiTargetNode|ImplicitRest/) }

      @filled ||= {}.compare_by_identity
      (@filled[m] ||= []) << f
      x = temp
      @edits[m] = lambda do
        set = @filled[m].map { "#{_1} = true" }.join("; ")
        @parent[m].is_a?(Prism::StatementsNode) && !@parent[m].body.last.equal?(m) ? "#{inner(m)}; #{set}" : "(#{x} = (#{inner(m)}); #{set}; #{x})"
      end
    end

    # 値を入れて、入れたことを覚える。文の値を使わないときは、2つの文にする
    def set(n, g, f)
      t = renamed(n, g)
      plain = @parent[n].is_a?(Prism::StatementsNode) && !@parent[n].body.last.equal?(n)
      plain ? "#{t}; #{f} = true" : "(#{t}; #{f} = true; #{g})"
    end

    def unset(n) = "raise(NameError, \"uninitialized class variable #{named(n)} in #{home(n).join("::")}\")"

    def call(n, g, f)
      case n.name
      when :class_variable_get then f ? "(#{f} ? #{g} : #{unset(n)})" : "(#{g})"
      when :class_variable_defined? then f ? "(#{f} ? true : false)" : "(true)"
      else
        v = text(n.arguments.arguments[1])
        f ? "(#{g} = (#{v}); #{f} = true; #{g})" : "(#{g} = (#{v}))"
      end
    end

    def renamed(n, g)
      # クラスの本体の文に書いた `$x ||= v` は、そのままでは読めない
      if SPACES.include?(@parent[@parent[n]].class) && (op = { Prism::ClassVariableOrWriteNode => "||", Prism::ClassVariableAndWriteNode => "&&" }[n.class])
        return "#{g} = (#{g} #{op} (#{text(n.value)}))"
      end

      g.b + render(start(n) + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes)
    end

    # `defined?(@@x)`
    def defined(d, n, f)
      v = d.value
      v = v.body.body[0] while v.is_a?(Prism::ParenthesesNode) && v.body.is_a?(Prism::StatementsNode) && v.body.body.size == 1
      raise GiveUp unless v.equal?(n) && n.is_a?(Prism::ClassVariableReadNode)

      @edits[d] = -> { f ? "(#{f} ? \"class variable\".freeze : nil)" : "\"class variable\".freeze" }
    end
  end
end
