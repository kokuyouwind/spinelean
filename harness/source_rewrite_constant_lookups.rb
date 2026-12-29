# frozen_string_literal: true

require_relative "source_rewrite_reflection"

module SourceRewrite
  # `M.const_get(name)` と `M.const_defined?(name)`（docs/decisions/2026-12-27-constant-lookups.md）。
  #
  #   M::N.const_get(:K)・C.const_get("M::K")   → M::N::K・M::K（K を書いた場所の名前）
  #   M.const_defined?(:K)                       → true
  #   M.const_get(s)                             → __sr_lookup_1(s)（名前で選ぶ関数。定義のない名前は NameError）
  #
  # 受け手は、いつも動く本体に書いたクラス・モジュールか、`Object` か、このファイルが開かない組み込みのクラスだけ。Ruby と同じ順
  # （自分、include したモジュール、上のクラス、Object）で文面からたどる。条件の中で入れた定数と、呼び出しより後に書いた定数は、
  # 動くときにあるかどうかが決まらないので、答えずに対象外で止める。NamespacePass が定数の名前を直せるように、その前に置く。
  class ConstLookupPass < Pass
    include Prelude

    LOOKUPS = %i[const_get const_defined?].freeze
    # 定数の表を、文面に見えない形で変えるもの
    HIDDEN = /\b(?:const_missing|const_set|remove_const|autoload|private_constant|constants|class_eval|module_eval|class_exec|instance_eval|eval|BasicObject|prepend|refine)\b|\bdef (?:\w+\.)?const_(?:get|defined\?)|:const_(?:get|defined\?)/n
    # 意味論にない、Object の定数
    OTHERS = %w[ARGF ARGV ENV STDERR STDIN STDOUT TOPLEVEL_BINDING].freeze

    # あるかどうかが起動のしかたなどで変わる定数。DATA は `__END__` があるとき、ほかは RubyGems と一緒に入る
    LOADED = %i[DATA RbConfig Monitor MonitorMixin RUBYGEMS_ACTIVATION_MONITOR].freeze

    # 意味論が値にできる組み込みのクラス
    VALUES = %w[Integer Float String Symbol Array Hash Range NilClass TrueClass FalseClass].freeze

    # 意味論にない、Object の定数か
    def self.unseen?(name) = OTHERS.include?(name) || LOADED.include?(name.to_sym) || name.start_with?("RUBY") || name == "CROSS_COMPILING"

    # クラス・モジュール1つ。consts は名前から [書き方, 位置]、includes は include したモジュールの [パス, 位置]、up は上のクラスのパス
    Space = Struct.new(:path, :consts, :includes, :up, :module?)

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| LOOKUPS.include?(n.name) && readable?(n) }
      return if calls.empty? || helpers_redefined? || reverse_redefined? || code.match?(HIDDEN)

      @spaces = {}
      read(@root.statements, [])
      # 本体の外で include したモジュールは、いつ入るかが決まらない
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :include && !@included&.include?(n) && !(n.receiver && n.arguments&.arguments.to_a.none? { |a| path_of(a) }) }

      @functions = {}
      calls.each { |n| lookup(n) }
      prepend_definitions { @functions.map { |text, name| "def #{name}#{text}" }.join.b } unless @functions.empty?
    end

    def readable?(n)
      as = n.arguments&.arguments || []
      [1, 2].include?(as.size) && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && as.none? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) || _1.is_a?(Prism::BlockArgumentNode) } &&
        (as[1].nil? || as[1].is_a?(Prism::TrueNode) || as[1].is_a?(Prism::FalseNode))
    end

    # いつも動く本体 body の定数を、表に入れる
    def read(body, at)
      space = @spaces[at] ||= Space.new(at, {}, [], nil, false)
      return unless body.is_a?(Prism::StatementsNode)

      body.body.each do |s|
        case s
        when Prism::ConstantWriteNode then add(space, s.name, s)
        when Prism::ClassNode, Prism::ModuleNode
          next unless s.constant_path.is_a?(Prism::ConstantReadNode) && !(at.empty? && CORE_NAMES.include?(s.name))

          add(space, s.name, s)
          read(s.body, [*at, s.name])
          inner = @spaces[[*at, s.name]]
          inner[:module?] = s.is_a?(Prism::ModuleNode)
          inner.up = [s.superclass, at] if s.is_a?(Prism::ClassNode) && s.superclass
        when Prism::CallNode
          next unless s.name == :include && s.receiver.nil? && !at.empty?

          (@included ||= {}.compare_by_identity)[s] = true
          (s.arguments&.arguments || []).reverse_each { |a| space.includes.unshift([a, at, s.location.start_offset]) }
        end
      end
    end

    def add(space, name, s)
      # `Goods = Shop::Item` の後の `class Goods` は、別の名前のクラスを開き直す
      raise GiveUp if (was = (@writes ||= {})[[space.path, name]]) && s.is_a?(Prism::ClassNode) && !(was.is_a?(Prism::CallNode) && was.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(was.receiver.name))

      @writes[[space.path, name]] = s.value if s.is_a?(Prism::ConstantWriteNode)
      # 代入は右辺を計算した後に、クラスは本体の前に入る
      at = s.is_a?(Prism::ConstantWriteNode) ? s : (s.is_a?(Prism::ClassNode) && s.superclass) || s.constant_path
      space.consts[name] ||= [[*space.path, name], at.location.end_offset]
      (@always ||= {}.compare_by_identity)[s] = true
    end

    # いつも動く本体の外で値を入れる名前
    def unsettled
      @unsettled ||= @nodes.each_with_object({}) do |n, h|
        next if @always&.include?(n)

        case n
        when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathTargetNode then h[n.name] = true
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode then h[n.target.name] = true
        when Prism::ClassNode, Prism::ModuleNode then h[n.constant_path.name] = true unless CORE_NAMES.include?(n.constant_path.name) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?
        end
      end
    end

    # 定数の式を、名前の並びに。`self::X` などは nil
    def path_of(n)
      case n
      when Prism::ConstantReadNode then [n.name]
      when Prism::ConstantPathNode then n.parent ? path_of(n.parent)&.push(n.name) : [n.name]
      end
    end

    # 場所 at に書いた定数の式が指すクラス・モジュールのパス。このファイルのものか、[:Object] か、組み込みの名前1つ
    def resolve(n, at)
      names = path_of(n) or return
      first, *rest = names
      root = n.is_a?(Prism::ConstantPathNode) && n.location.slice.start_with?("::")
      home = root ? (@spaces.key?([first]) ? [] : nil) : at.size.downto(0).map { at[0, _1] }.find { |s| @spaces[s]&.consts&.key?(first) }
      return if unsettled[first]
      return (rest.empty? && CORE_NAMES.include?(first) ? [first] : nil) if home.nil?

      full = [*home, first, *rest]
      full if @spaces.key?(full)
    end

    def scope_path(n)
      out = []
      while (n = enclosing(n, Prism::ClassNode, Prism::ModuleNode))
        out.unshift(n.constant_path.is_a?(Prism::ConstantReadNode) ? n.name : nil)
      end
      out unless out.include?(nil)
    end

    # 受け手のパス。[] は Object
    def receiver(n)
      r = n.receiver
      return main_class?(r) ? [] : class_of_self(r) if r.is_a?(Prism::CallNode)
      return own_space(n) if r.nil? || r.is_a?(Prism::SelfNode)

      at = scope_path(n) or return
      return [] if path_of(r) == [:Object] && !unsettled[:Object] && @spaces.none? { |_, x| x.consts.key?(:Object) }

      resolve(r, at)
    end

    # レシーバのない呼び出しは、本体に書いたものと、継承も extend もされないクラス・モジュールの関数の中なら、そのクラス・モジュールから
    def own_space(n)
      d = enclosing(n, Prism::DefNode)
      at = scope_path(n) or return
      # クラス・モジュールの本体で動く呼び出し
      return (at if @spaces.key?(at) && !at.empty? && !enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::SingletonClassNode)) if d.nil?
      return unless d.receiver.is_a?(Prism::SelfNode) && enclosing(d, Prism::ClassNode, Prism::ModuleNode) && @spaces.key?(at) && !enclosing(d, Prism::SingletonClassNode)

      # 下のクラスから呼んでも、どの下のクラスにもない名前なら、答えは同じ
      name = n.arguments&.arguments&.first
      at if !inherited?(at.last) || name.is_a?(Prism::SymbolNode) && !subclass_made? && !unsettled[name.unescaped.to_sym] && @spaces.all? { |path, s| path.empty? || path == at || !s.consts.key?(name.unescaped.to_sym) }
    end

    # 継承されないクラスのメソッドの中の `self.class`
    def class_of_self(r)
      return unless r.name == :class && r.receiver.is_a?(Prism::SelfNode) && r.arguments.nil? && r.block.nil? && !method_names.include?(:class)

      d = enclosing(r, Prism::DefNode)
      return unless d && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ClassNode) && !code.match?(/\b(?:instance_exec|define_method|class_exec)\b/n) && (at = scope_path(r)) && @spaces.key?(at)

      at unless inherited?(at.last)
    end

    # name のクラスを継承するクラスがありうるか。上のクラスが、計算した値か、クラスを入れ直した定数なら、どのクラスかわからない
    def inherited?(name)
      return true if subclass_made?

      @nodes.grep(Prism::ClassNode).any? do |c|
        next if c.superclass.nil? || made_struct?(c.superclass)

        up = path_of(c.superclass)
        up.nil? || up.last == name || aliased_constants.include?(up.last)
      end
    end

    # クラスを入れたかもしれない定数。`P = Struct.new(:x)` は新しいクラス
    def aliased_constants
      @aliased_constants ||= @nodes.each_with_object([]) do |n, out|
        case n
        when Prism::ConstantWriteNode then out << n.name unless made_struct?(n.value)
        when Prism::ConstantTargetNode, Prism::ConstantPathTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode then out << n.name
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode then out << n.target.name
        end
      end
    end

    def made_struct?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && { Struct: :new, Data: :define }[n.receiver.name] == n.name

    # トップレベルの `self.class`
    def main_class?(r) = r.name == :class && r.receiver.is_a?(Prism::SelfNode) && enclosing(r, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil?

    # path のクラス・モジュールから見える定数の表。名前から [書き方, 位置]。たどれなければ nil
    def table(path, inherit, before)
      return @spaces[path].consts if !inherit && @spaces.key?(path)

      line = ancestors(path, before) or return
      line.reverse.reduce({}) { |h, p| h.merge(@spaces[p].consts) }
    end

    # Object を除いた祖先のうち、このファイルのもの。定数を持つ組み込みのクラスがあれば nil
    def ancestors(path, before, seen = [])
      return if seen.include?(path)
      return [] if path.size == 1 && CORE_NAMES.include?(path[0]) && !@spaces.key?(path) && bare_core?(path[0])

      s = @spaces[path] or return
      out = [path]
      s.includes.each do |a, at, pos|
        return if pos > before
        more = (p = resolve(a, at)) && ancestors(p, before, [*seen, path]) or return
        out += more
      end
      if s.up
        more = (p = resolve(*s.up)) && ancestors(p, before, [*seen, path]) or return
        out += more
      end
      # 上のクラスなどがもう持つモジュールの include は、並びを変えない。同じ名前の定数があるときは、どれが先かを決めない
      return if out.uniq! && out.flat_map { |x| @spaces[x].consts.keys }.tally.any? { |_, c| c > 1 }

      out
    end

    # 自分と祖先（Object より下）に定数を持たない組み込みのクラス
    def bare_core?(name)
      k = Object.const_get(name)
      name != :Kernel && k.is_a?(Module) && (k.ancestors - Object.ancestors).all? { |a| a.constants(false).empty? }
    end

    def lookup(n)
      path = receiver(n) or return
      as = n.arguments.arguments
      from = seen_from(n)
      inherit = !as[1].is_a?(Prism::FalseNode)
      return unless made?(path, from)
      return core_lookup(n, path, inherit, from) unless path.empty? || @spaces.key?(path) || bare_core?(path[0])

      own = path.empty? || @spaces.key?(path) ? table(path, inherit, from) : {}
      return if own.nil?

      # Object の定数は、いちばん後に見える
      own = @spaces[[]].consts.merge(own) if inherit
      if (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped.ascii_only?
        found = literal(n, path, own, inherit, as[0].unescaped, from)
        return @edits[n] = -> { found } if found
      end

      name = function(n.name, path, own, inherit, from)
      @edits[n] = -> { "#{name}(#{text(as[0])})" }
    end

    # 呼び出しの位置 from で、受け手のクラス・モジュールがもうあるか。なければ、受け手を読んだところで NameError になる
    def made?(path, from) = !@spaces.key?(path) || path.each_index.all? { |i| settled(@spaces[path[0, i]].consts, path[i], from) }

    # リテラルの名前の答え。関数に任せるときは nil
    def literal(n, path, own, inherit, name, from)
      root = name.start_with?("::")
      return if root && !path.empty?

      first, *rest = name.delete_prefix("::").split("::", -1).map(&:to_sym)
      at = first && settled(own, first, from)
      rest.each do |x|
        return unless at && @spaces.key?(at) && (inner = table(at, inherit, from))

        at = settled(inner, x, from)
      end
      return n.name == :const_get ? "#{"::" if shadowed?(at[0], n)}#{at.join("::")}" : "true" if at
      # 組み込みの定数
      return unless rest.empty? && !root && first && (inherit || path.empty?) && !own.key?(first) && !unsettled[first] && (CORE_NAMES.include?(first) || (path.empty? && OTHERS.include?(first.to_s)))

      n.name == :const_get ? "#{"::" if shadowed?(first, n)}#{first}" : "true"
    end

    # n を書いた場所からは、名前 name が、トップレベルのものでなく、囲むクラス・モジュールのものになりうるか
    def shadowed?(name, n)
      at = scope_path(n) or return true
      (1..at.size).any? { |i| !(t = table(at[0, i], true, @src.bytesize)) || t.key?(name) }
    end

    # n が動くとき、文面のどこまでが動き終えているか。メソッドの中なら、その定義の後の、定義だけの文の終わりまで
    def seen_from(n)
      at = n.location.start_offset
      return at if enclosing(n, Prism::DefNode).nil? || hooks?

      rest = @root.statements.body.drop_while { |s| s.location.end_offset < at }.take_while { |s| quiet?(s) }
      rest.empty? ? at : rest.last.location.end_offset
    end

    # 読み込んだファイルの定数は、文面から見えない
    def loads? = code.match?(/\b(?:require|require_relative|load)\b/n)

    # 呼び出しの位置 from で、もう値の入っている定数の書き方
    def settled(own, name, from)
      path, pos = own[name]
      path if path && pos < from && !unsettled[name]
    end

    # 組み込みのクラスの定数。書いた名前だけ
    def core_lookup(n, path, inherit, from)
      a = n.arguments.arguments[0]
      return unless (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.b.match?(/\A[A-Z]\w*\z/n)

      name = a.unescaped.to_sym
      k = Object.const_get(path[0])
      return if !k.is_a?(Module) || unsettled[name] || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| c.constant_path.respond_to?(:name) && c.constant_path.name == path[0] }

      if (inherit ? k.ancestors - Object.ancestors : [k]).any? { |x| x.const_defined?(name, false) } then @edits[n] = -> { n.name == :const_get ? "#{path[0]}::#{name}" : "true" }
      elsif inherit && !shadowed?(name, n) && (@spaces[[]].consts.key?(name) ? settled(@spaces[[]].consts, name, from) : CORE_NAMES.include?(name)) then @edits[n] = -> { n.name == :const_get ? name.to_s : "true" }
      elsif n.name == :const_defined? && !loads? && !@spaces[[]].consts.key?(name) && !ConstLookupPass.unseen?(name.to_s) then @edits[n] = -> { "false" }
      end
    end

    # 名前で選ぶ関数の名前。同じ関数は使い回す
    def function(kind, path, own, inherit, from)
      text = function_text(kind, path, own, inherit, from)
      (@functions[text] ||= "#{PREFIX}lookup_#{@functions.size + 1}")
    end

    # 表 own の名前のうち、呼び出しの位置 from で答えられるもの
    def ready(own, kind, from)
      # `const_get` の関数は値を返すので、値にならないモジュールは答えない
      own.filter_map { |k, (at, pos)| [k, at] if pos < from && !unsettled[k] && !(kind == :const_get && @spaces[at]&.module? && !(@from_top && plain_module?(at))) }
    end

    # ModuleValuePass がクラスの値にできるモジュールか
    def plain_module?(at)
      at.size == 1 && @nodes.grep(Prism::ClassNode).none? { |c| c.name.to_s.start_with?(at[0].to_s) } && !code.match?(/\b(?:module_function|include|extend|prepend|ancestors|superclass)\b/n) && !code.match?(ModuleValuePass::SHOWN) && @nodes.grep(Prism::ModuleNode).select { |m| m.name == at[0] }.then { |ms| ms.size == 1 && @parent[@parent[ms[0]]].is_a?(Prism::ProgramNode) && descendants(ms[0]).drop(1).none? { |x| x.is_a?(Prism::ModuleNode) || x.is_a?(Prism::ClassNode) } }
    end

    # own から `::` でたどれるクラス・モジュールの、たどる名前とパスと表
    def inner_spaces(own, inherit, from, prefix = "", seen = [])
      own.flat_map do |k, (at, _)|
        next [] unless settled(own, k, from) && @spaces.key?(at) && !seen.include?(at) && (inner = table(at, inherit, from))

        [["#{prefix}#{k}", at, inner], *inner_spaces(inner, inherit, from, "#{prefix}#{k}::", [*seen, at])]
      end
    end

    def function_text(kind, path, own, inherit, from)
      # `M.const_get(:M)` のように、モジュールから引いたときは答えない
      @from_top = path.empty?
      get = kind == :const_get
      inner = inner_spaces(own, inherit, from)
      open = ready(own, kind, from).map { |k, at| [k.to_s, at] }
      # 文面に名前がある、値にできる組み込みのクラス
      if get && (inherit || path.empty?)
        named = @nodes.of(Prism::StringNode, Prism::SymbolNode).map { |n| n.unescaped.b }
        open += (VALUES & named).reject { |k| own.key?(k.to_sym) || unsettled[k.to_sym] }.map { |k| [k, [k]] }
      end
      whens = [*open, *inner.flat_map { |to, _, t| ready(t, kind, from).map { |k, at| ["#{to}::#{k}", at] } }].map { |k, at| "when #{k.to_sym.inspect} then #{get ? at.join("::") : "true"}; " }.join
      unsure = unsettled.keys.map(&:to_s) | LOADED.map(&:to_s)
      missing = lambda { |to, t|
        names = (unsure | t.keys.map(&:to_s)) - ready(t, kind, from).map { _1[0].to_s }
        [names, get ? "raise(NameError, \"uninitialized constant #{"#{to.join("::")}::" unless to.empty?}\#{k}\")" : "return(false)"]
      }
      nested = inner.map { |to, at, t|
        names, answer = missing[at, t]
        "k = s.delete_prefix(\"#{to}::\"); #{answer} if s.match?(/\\A#{to}::[A-Z][A-Za-z0-9_]*\\z/) && !#{Listed.text(names, "k")}; "
      }
      names, answer = missing[path, own]
      core = (inherit || path.empty? ? CORE_NAMES.map(&:to_s) + OTHERS : []) - own.keys.map(&:to_s) - unsure
      doubt = "#{PREFIX}out_of_model(\"looking up a constant that may not be set yet\")"
      doubt += " if k.start_with?(\"RUBY\") || k == \"CROSS_COMPILING\" || #{Listed.text(get ? names | core : names, "k")}" unless loads?
      "(n); " \
        "raise(TypeError, \"no implicit conversion of \#{n.nil? ? \"nil\" : n.is_a?(TrueClass) ? \"true\" : n.is_a?(FalseClass) ? \"false\" : n.class} into String\") if n.nil? || n.is_a?(Integer) || n.is_a?(Float) || n.is_a?(TrueClass) || n.is_a?(FalseClass) || n.is_a?(Array) || n.is_a?(Hash); " \
        "#{PREFIX}out_of_model(\"a constant name with a value other than a Symbol or a String\") unless n.is_a?(Symbol) || n.is_a?(String); s = n.to_s; " \
        "#{"case s.to_sym; #{whens}else; " unless whens.empty?}" \
        "#{nested.join unless loads?}" \
        "#{PREFIX}out_of_model(\"looking up a constant by a path that is not in this file\") if s.include?(\":\") || !s.ascii_only? || s.downcase.include?(\"#{PREFIX}\"); " \
        "raise(NameError, \"wrong constant name \#{s}\") unless s.match?(/\\A[A-Z][A-Za-z0-9_]*\\z/); k = s; " \
        "#{"return true if #{Listed.text(core, "k")}; " unless get || core.empty?}#{doubt}; #{answer}; #{"end; " unless whens.empty?}end; "
    end
  end
end
