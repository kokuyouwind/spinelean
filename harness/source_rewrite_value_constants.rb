# frozen_string_literal: true

require_relative "source_rewrite_class_variables"

module SourceRewrite
  # クラス・モジュールを開く文を、書いた順に、名前のない写しに動かし、どのクラスから見える定数がどこのものかを CRuby に答えさせる。
  # prepend や、同じモジュールを2度 include したときの並びを、書き換える側で作り直さないため（docs/decisions/2026-12-27-class-bodies.md）。
  class ConstantStates
    # 開く文（:open）・混ぜる文（:mix）・定数の定義（:const）。at は文面の中の位置
    Event = Struct.new(:at, :kind, :path, :value)
    # 写しの定数の値。どのクラスの本体で定義したか
    Home = Struct.new(:path)

    def initialize(events)
      @events = events.sort_by.with_index { |e, i| [e.at, i] }
      @answers = {}
    end

    # name の定義を持つクラスの名前の、位置 from からあとの移り変わり。[p, [定義, …]] の並び。定義がないあいだは nil。
    # once なら、from のときのものだけ
    def answers(name, from, once)
      @answers[[name, from, once]] ||= begin
        spaces = {}
        seen = Hash.new { |h, p| h[p] = [] }
        record = -> { spaces.each { |p, m| (d = definer(spaces, m, name)) == seen[p].last && !seen[p].empty? || seen[p] << d } }
        before, after = @events.partition { |e| e.at < from }
        before.each { |e| apply(spaces, e) }
        record.call
        after.each { |e| apply(spaces, e); record.call } unless once
        seen
      end
    end

    private

    def definer(spaces, m, name)
      found = m.const_get(name) if m.const_defined?(name)
      return found.path if found.is_a?(Home)

      (m.ancestors - Object.ancestors).find { |k| k.const_defined?(name, false) }&.then { |k| k.name.split("::").map(&:to_sym) }
    end

    def apply(spaces, e)
      case e.kind
      when :open
        type, up = e.value
        spaces[e.path] ||= type == :module ? Module.new : Class.new(up ? found(spaces, up) : Object)
        (home = spaces[e.path[0..-2]]) && !home.const_defined?(e.path.last, false) && home.const_set(e.path.last, Home.new(e.path[0..-2]))
      when :mix then spaces[e.path].public_send(e.value[0], *e.value[1].map { |p| found(spaces, p) })
      when :const then spaces[e.path].const_defined?(e.value, false) || spaces[e.path].const_set(e.value, Home.new(e.path))
      end
    rescue TypeError, ArgumentError, NoMethodError
      raise GiveUp
    end

    def found(spaces, p) = spaces[p] || p.reduce(Object) { |m, k| m.const_defined?(k) ? m.const_get(k) : raise(GiveUp) }
  end

  # 値にしたクラス・モジュールの定数 `k::X` と `k.const_get(:X)`。値がどのクラスかで、文面から決まる定数を選ぶ
  # （docs/decisions/2026-12-27-class-bodies.md）。
  #
  #   def code(k) = k::CODE      def code(k) = (A == k ? A::CODE : B == k ? A::CODE : C == k ? raise(NameError, "uninitialized constant C::CODE") : …)
  #
  # このファイルのクラスは全部、モジュールは値として使うものだけを並べる。どれでもない値なら、意味論の対象外にする。
  class ValueConstantPass < ClassVariablePass
    # 定数が後から増える・減る・見えなくなるもの、クラスの値の比較や表示を変えるもの
    REFUSED = /\b(?:const_set|const_missing|remove_const|private_constant|public_constant|deprecate_constant|autoload|class_eval|module_eval|class_exec|module_exec|instance_eval|instance_exec|eval|binding|extend_object|append_features|refine|TracePoint)(?!\w)|\b(?:Class|Module)\.new\b/n
    # クラスでない値のうち、例外の文に出る形が文面から決まるもの
    PLAIN = %w[NilClass Integer Float String Symbol].freeze
    WIDE = %i[Object Kernel BasicObject Module Class].freeze
    # クラスの並びを変えるもの
    MIXES = %i[include prepend].freeze
    # 名前を文字列でも受け取って、メソッドを定義するもの
    NAMING = %i[define_method define_singleton_method alias_method attr attr_reader attr_accessor send __send__ public_send].freeze

    private

    def plan
      uses = @nodes.of(Prism::ConstantPathNode, Prism::CallNode).select { |n| n.is_a?(Prism::CallNode) ? got?(n) : dynamic?(n) }
      return if uses.empty? || code.match?(REFUSED) || own_raise? || compares_classes? || error_parts_read?(added: false) || twisted?

      uses.each do |n|
        kept = @edits.dup
        select(n)
      rescue GiveUp
        @edits = kept
      end
    end

    # どのクラスからも見える定数を足しうるか、`module M; class String::A` や `class Alias`・`class Alias::A` のように、書いた名前のとおりでないクラスの中を開くか
    def twisted?
      all_spaces.any? do |p, cs|
        p.size == 1 && WIDE.include?(p[0]) || aliased?(p) || cs.any? do |c|
          next false unless c.constant_path.is_a?(Prism::ConstantPathNode) && c.constant_path.parent

          home = [*(up = owner(c)) && path(up), c.constant_path.slice[/\A(?:::)?(\w+)/, 1].to_sym]
          !all_spaces.key?(home) && (up || !CORE_NAMES.include?(home[0]))
        end
      end
    end

    # 足した `raise` が、Kernel の raise でないメソッドを呼びうるか
    def own_raise? = @src.include?("BasicObject") || defines?(:raise)

    def defines?(*names)
      @nodes.grep(Prism::DefNode).any? { |d| names.include?(d.name) } || code.match?(/(?::|\balias\s+)(?:#{names.map { Regexp.escape(_1.to_s) }.join("|")})(?![\w=~])/n) ||
        @nodes.grep(Prism::CallNode).any? { |c| NAMING.include?(c.name) && arguments(c).any? { |a| a.is_a?(Prism::StringNode) && names.include?(a.unescaped.to_sym) } }
    end

    # 足した式が呼ぶ `==`・`is_a?`・`class`・`nil?` と、クラスの並びを変える include・prepend を、このファイルが定義しうるか。`inspect` はクラスの値のものだけ
    def compares_classes?
      defines?(:==, :is_a?, :class, :nil?, *MIXES) || @nodes.grep(Prism::DefNode).any? do |d|
        next false unless d.name == :inspect

        home = enclosing(d, Prism::SingletonClassNode, *SPACES)
        d.receiver || home.nil? || !home.is_a?(Prism::ClassNode) || CORE_NAMES.include?(home.name)
      end
    end

    # `X::K` の X が、クラス・モジュールの名前でない式か。ほかのクラスの別名の定数も、値として扱う
    def dynamic?(n)
      up = @parent[n]
      return false if n.parent.nil? || n.name.nil? || up.is_a?(Prism::ConstantPathWriteNode) || SPACES.include?(up.class) && up.constant_path.equal?(n)
      return dynamic?(n.parent) if n.parent.is_a?(Prism::ConstantPathNode)

      !n.parent.is_a?(Prism::ConstantReadNode) || alias?(n.parent.name)
    end

    # `k.const_get(:X)`・`k.const_defined?(:X)`。前の段（ConstLookupPass）が読めなかったもの
    def got?(n)
      return false unless ConstLookupPass::LOOKUPS.include?(n.name) && n.receiver && !n.safe_navigation? && n.block.nil? && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name }

      as = arguments(n)
      as.size == 1 && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.b.match?(/\A[A-Z]\w*\z/n)
    end

    # `BLOCK = Probe::Block` のように、クラスでない書き方で1度だけ値を入れる定数か
    def alias?(name)
      writes = @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name == name }
      writes.size == 1 && !record?(writes[0].value) && all_spaces.none? { |p, _| p.last == name }
    end

    # `Goods = Shop::Item` の後の `class Goods` のように、代入した名前で開き直すか
    def aliased?(p) = @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == p.last && !record?(w.value) && [*(c = owner(w)) && path(c), w.name] == p }

    def all_spaces = @all_spaces ||= @nodes.select { |c| SPACES.include?(c.class) }.group_by { path(_1) }

    def records = @records ||= @nodes.grep(Prism::ConstantWriteNode).select { |w| record?(w.value) }.map { |w| [*(c = owner(w)) && path(c), w.name] }

    def module?(p) = all_spaces[p]&.first.is_a?(Prism::ModuleNode)

    # モジュール p を、include・extend の引数や受け手でなく、値として使うところがあるか
    def handed?(p) = (@handed ||= {}).fetch(p) { @handed[p] = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode).any? { |n| value_of?(p, n) } }

    def value_of?(p, n)
      up = @parent[n]
      if n.is_a?(Prism::SelfNode)
        return false unless up.is_a?(Prism::ConstantPathNode) || up.is_a?(Prism::CallNode) && ConstLookupPass::LOOKUPS.include?(up.name)

        return (c = owner(n)) && path(c) == p
      end
      return false unless n.name == p.last
      # `f(x)::M::X` の M
      return true if n.is_a?(Prism::ConstantPathNode) && dynamic?(n)
      return false if up.is_a?(Prism::ConstantPathNode) || up.is_a?(Prism::RescueNode) || SPACES.include?(up.class) || up.is_a?(Prism::CallNode) && up.receiver.equal?(n)

      c = @parent[up]
      !(up.is_a?(Prism::ArgumentsNode) && c.is_a?(Prism::CallNode) && %i[include prepend extend is_a? kind_of? === raise].include?(c.name))
    end

    def select(n)
      d = @parent[n] if @parent[n].is_a?(Prism::DefinedNode)
      raise GiveUp if heredocs_in?(n) || d.nil? && enclosing(n, Prism::DefinedNode) || d && !(held(n.is_a?(Prism::CallNode) ? n.receiver : n.parent) || n.is_a?(Prism::ConstantPathNode) && n.parent.slice == "self.class")

      name = n.is_a?(Prism::CallNode) ? arguments(n)[0].unescaped.to_sym : n.name
      asks = n.name == :const_defined?
      raise GiveUp if written_elsewhere?(name) || n.is_a?(Prism::CallNode) && ConstLookupPass.unseen?(name.to_s) || asks && code.match?(/\b(?:require|require_relative|load)\b/n)

      arms = arms(n, name, d || asks)
      raise GiveUp if arms.none? { |_, x| x } && !asks && core_constant?(name)

      r = n.is_a?(Prism::CallNode) ? n.receiver : n.parent
      held = held(r)
      t = held || temp
      set = -> { held ? "" : "#{t} = (".b + text(r) + "); ".b }
      # Comparable を持つ値の `==` は自作の <=> を呼ぶので、クラスのほうに聞く。
      # まだ定義していないクラスの名前を読まないように、定義の順に並べ、クラスでない値は、後で定義するクラスより先に調べる
      last = d ? "nil" : "#{PREFIX}out_of_model(\"a constant of a value that is not a class in this file\")"
      before, after = arms.partition { |p, _| opened(p) < start(n) }
      cases = [before, after].map { |as| as.sort_by.with_index { |(p, _), i| [opened(p), i] }.map { |p, x| "#{p.join("::")} == #{t} ? #{asks ? !x.nil? : d ? x ? '"constant".freeze' : "nil" : x ? x.join("::") : "raise(NameError, \"uninitialized constant #{p.join("::")}::#{name}\")"}" } }
      cases[0] << "#{PLAIN.map { |k| "#{t}.is_a?(#{k})" }.join(" || ")} ? #{not_class(n, t)}" unless d
      # 定数 `Class` を書くと、モジュールの値をクラスにする段（ModuleValuePass）が止まるので、名前で比べる
      cases[0] << "![\"Class\", \"Module\"].include?(#{t}.class.name) ? #{last}" if after.any?
      @edits[d || n] = -> { "(#{set.call}#{cases.flatten.join(" : ")} : #{last})" }
    end

    # 組み込みのクラスか、読み込むライブラリが持つ名前かもしれないか
    def core_constant?(name)
      code.match?(/\brequire\b/n) || ConstLookupPass.unseen?(name.to_s) || CORE_NAMES.any? { |k| Object.const_defined?(k) && (m = Object.const_get(k)).is_a?(Module) && m.const_defined?(name) }
    end

    # 数や文字列などの値 t で n を読んだときの例外
    def not_class(n, t)
      return "raise(TypeError, \"\#{#{t}.inspect} is not a class/module\")" if n.is_a?(Prism::ConstantPathNode)

      "raise(NoMethodError, \"undefined method '#{n.name}' for \#{#{t}.nil? || true == #{t} || false == #{t} ? #{t}.inspect : \"an instance of \#{#{t}.class}\"}\")"
    end

    # クラス p をはじめに開く位置。組み込みのクラスなら 0
    def opened(p) = (@opened ||= {})[p] ||= all_spaces[p]&.map { |c| c.location.end_offset }&.min || @nodes.grep(Prism::ConstantWriteNode).find { |w| p.size == 1 && w.name == p[0] && record?(w.value) }&.then { |w| w.location.end_offset } || 0

    # 値になりうるクラスと、そこから見える name の名前（なければ nil）の組の並び
    def arms(n, name, asked)
      answers = states.answers(name, start(n), enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode).nil?)
      own = answers.filter_map do |p, ds|
        next if module?(p) && !handed?(p)

        # 読む前に中身が変わると、どちらになるかは動かすときに決まる。まだ値の入っていない定数だけは、読むと NameError になる
        # （`defined?` の答えは、入る前と後で違う）
        ds = ds.last(1) if ds.size == 2 && ds[1] == p && set_at_birth?(p, name)
        raise GiveUp if ds.size > 2 || ds.size == 2 && (asked || ds[0] || named_space?(ds[1], name) || ds[1] != p && !calm_after?(p, start(n)))

        [p, ds.last && [*ds.last, name]]
      end
      arms = own + core_arms(name)
      if n.is_a?(Prism::CallNode)
        # BasicObject を継承したクラスからは、Object の定数が見えない
        raise GiveUp if @src.include?("BasicObject")
        arms = arms.map { |p, x| [p, x || outside(name)] }
        raise GiveUp if asked && arms.any? { |_, x| x == [name] } && !there?(name, start(n))
      end
      raise GiveUp if arms.flat_map(&:compact).any? { |p| shadowed?(p[0], n) }
      arms
    end

    # クラス p の定数 name を、はじめて開いた本体の先頭で、ほかの文より先に入れるか。入る前の p は、だれも読めない
    def set_at_birth?(p, name)
      first = all_spaces.fetch(p, []).min_by { |c| start(c) } or return false
      return false if %i[inherited included extended prepended method_added singleton_method_added const_added append_features].any? { |h| method_names.include?(h) }

      before = body_of(first).take_while { |s| !(s.is_a?(Prism::ConstantWriteNode) && s.name == name) }
      before.size < body_of(first).size && before.all? { |s| quiet?(s) } && plain_value?(body_of(first)[before.size].value)
    end

    def plain_value?(v) = descendants(v).none? { |x| [Prism::CallNode, Prism::SelfNode, Prism::XStringNode].any? { |k| x.is_a?(k) } }

    def named_space?(p, name) = all_spaces.key?(p + [name])

    # 位置 from より後ろのクラス p の本体が、定義だけでできているか
    def calm_after?(p, from) = all_spaces.fetch(p, []).all? { |c| start(c) < from || body_of(c).all? { |s| quiet?(s) } }

    # `const_get` が、Object の中から見つける定数
    def outside(name)
      made = @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name == name && owner(w).nil? }
      return [name] if made.any? || all_spaces.key?([name]) || CORE_NAMES.include?(name)
    end

    # トップレベルの名前 name が、位置 from でもう入っているか
    def there?(name, from)
      made = @nodes.select { |w| (w.is_a?(Prism::ConstantWriteNode) || SPACES.include?(w.class)) && w.name == name && owner(w).nil? }
      made.any? ? made.any? { |w| w.location.end_offset < from && always?(w) } : CORE_NAMES.include?(name)
    end

    # n を書いた場所からは、名前 name が、トップレベルのものでなく、囲むクラスのものになるか
    def shadowed?(name, n)
      home = owner(n) or return false
      full = path(home)
      last = states.answers(name, @src.bytesize, true)
      (1..full.size).any? { |i| last[full.take(i)]&.last }
    end

    # 名前の定数を、クラスの本体の `X = v` のほかの書き方でも定義するか
    def written_elsewhere?(name)
      @nodes.of(Prism::ConstantPathWriteNode).any? { |w| w.target.name == name } ||
        @nodes.any? { |w| w.class.name.match?(/Constant\w*TargetNode|Constant\w*(?:Or|And|Operator)WriteNode/) && w.respond_to?(:name) && w.name == name } ||
        @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == name && enclosing(w, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::SingletonClassNode) }
    end

    # 2回読んでも同じ値の変数
    def held(r)
      return "self" if r.is_a?(Prism::SelfNode)

      r.name.to_s if r.is_a?(Prism::LocalVariableReadNode) || r.is_a?(Prism::ConstantReadNode)
    end

    # 組み込みのクラス・モジュールのうち、このファイルで値として使うもの
    def core_arms(name)
      seen = @nodes.grep(Prism::ConstantReadNode).map(&:name).uniq
      (CORE_NAMES & seen).reject { |k| all_spaces.key?([k]) || records.include?([k]) }.filter_map do |k|
        next unless Object.const_defined?(k) && (m = Object.const_get(k)).is_a?(Module) && handed?([k])
        next [[k], outside(name)] if m == Object
        raise GiveUp if m == BasicObject

        [[k], (m.ancestors - Object.ancestors).any? { _1.const_defined?(name, false) } ? [k, name] : nil]
      end
    end

    def states = @states ||= ConstantStates.new(events)

    def events
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |c| MIXES.include?(c.name) && !mix?(c) } || code.match?(/:(?:include|prepend)\b/n)

      @nodes.filter_map do |n|
        case n
        when *SPACES
          raise GiveUp unless always?(n)
          up = n.superclass if n.is_a?(Prism::ClassNode)
          ConstantStates::Event.new(start(n), :open, path(n), [n.is_a?(Prism::ModuleNode) ? :module : :class, up && !record?(up) ? resolve(up, path(n)[0..-2]) : nil])
        when Prism::ConstantWriteNode
          next ConstantStates::Event.new(start(n), :open, [n.name], [:class, nil]) if owner(n).nil? && record?(n.value)

          ConstantStates::Event.new(n.location.end_offset, :const, path(owner(n)), n.name) if owner(n)
        when Prism::CallNode
          ConstantStates::Event.new(start(n), :mix, path(owner(n)), [n.name, arguments(n).map { |a| resolve(a, path(owner(n))) }]) if MIXES.include?(n.name) && n.receiver.nil?
        end
      end
    end

    # クラスの本体の文としての include・prepend か、組み込みの値へのよその `include`
    def mix?(c) = c.receiver.nil? && SPACES.include?(@parent[@parent[c]].class) && always?(owner(c)) || c.name == :prepend && c.receiver && constant?(arguments(c)[0] || c)

    # 前のクラスの別名でなく、Struct などの名前も知っている
    def resolve(k, scope)
      scope.size.downto(0) { |i| return scope.take(i) + [k.name] if k.is_a?(Prism::ConstantReadNode) && records.include?(scope.take(i) + [k.name]) }
      super
    end
  end
end
