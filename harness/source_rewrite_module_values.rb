# frozen_string_literal: true

require_relative "source_rewrite_modules"

module SourceRewrite
  # 値として使うモジュールを、クラスにする（docs/decisions/2026-12-25-module-values.md）。意味論のクラスの値は、クラスだけなので。
  #
  #   module Json; def self.load(s) = …; end          class Json; def self.load(s) = …; end
  #   store = Json; store.load(s)                     store = Json; store.load(s)
  #   xs.grep(Comparable)                             xs.grep(Comparable__sr_v)
  #
  # クラスにするのは、include・extend・prepend に使わないモジュールだけ。使うモジュール M の値は、ast.rb が M という名前のクラスの値に読む
  # `M__sr_v` にする（docs/decisions/2026-12-27-core-calls.md）。Comparable・Enumerable・Kernel は、ast.rb が、その名前のクラスの値に読む。
  # モジュールとクラスの違い（`x.class`・`superclass`・`new` など）が見えうるファイルは、書き換えない。
  class ModuleValuePass < Pass
    include Prelude
    include ModuleForms

    BUILT_IN = %i[Comparable Enumerable Kernel].freeze
    # モジュールとクラスで答えが変わるものや、クラスの中身を見せるもの
    SHOWN = /\b(?:superclass|allocate|subclasses|attached_object|ancestors|instance_methods|public_instance_methods|private_instance_methods|instance_method|public_instance_method|method_defined\?|included_modules|refine|using|remove_const|const_set|ObjectSpace|Marshal|singleton_class|TracePoint|binding|eval|instance_eval|class_eval|module_eval|class_exec|module_exec|define_method|full_message|detailed_message|set_temporary_name|const_source_location|inherited|class_variable_\w+|undefined_instance_methods|dup|clone|autoload|owner|receiver)(?!\w)/n
    MIXINS = %i[include extend prepend using refine].freeze
    # クラスだけにあるメソッドや、値の種類を聞くもの
    ASKS = %i[class new allocate superclass is_a? kind_of? respond_to? public_send send __send__ method].freeze

    private

    def plan
      facts
      return if @nodes.grep(Prism::ConstantReadNode).none? { |n| value?(n) }
      # `x.superclass` は、ask が、モジュールの値を受け手にしたら止まる形にする
      shown = code.gsub(RespondPass::ADDED, "")
      shown = shown.gsub(/\.superclass\b/n, "") unless own_name?(:superclass)
      # 自作の `method_defined?` を呼ぶところも、受け手がモジュールの値なら止まる
      shown = shown.gsub(/(?:\.|\bdef )method_defined\?/n, "") if (@own_asked = own_name?(:method_defined?))
      raise GiveUp if shown.match?(SHOWN) || own_name?(:===)

      names = @nodes.grep(Prism::ConstantReadNode).select { |n| value?(n) }.map(&:name).uniq
      own, built_in = names.partition { |n| !BUILT_IN.include?(n) }
      raise GiveUp if built_in.any? { |n| extends_class?(n) }
      # モジュールの継承は TypeError になる
      raise GiveUp if @nodes.grep(Prism::ClassNode).any? { |c| c.superclass.is_a?(Prism::ConstantReadNode) && names.include?(c.superclass.name) }
      mixed, @names = own.partition { |n| @nodes.grep(Prism::CallNode).any? { |x| mixes?(x, n) } }
      raise GiveUp unless @names.all? { |n| convertible?(n) } && mixed.all? { |n| shown_only?(n) }
      @ordered = []
      @values = names
      @nodes.each { |n| ask(n) }
      @names.each { |n| modules(n).each { |m| @edits[m] = -> { "class#{marked(m)}" } } }
      @nodes.grep(Prism::ConstantReadNode).each { |n| @edits[n] = -> { "#{n.name}#{PREFIX}v" } if value?(n) && (built_in + mixed).include?(n.name) }
      ordered_definition
      class_only_definition
      class_of_definition(names)
      messages(own)
    end

    # 意味論が、クラスにしたモジュールを見分けて答えるメソッドを、値に呼びうるか
    TOLD = /\b(?:include\?|is_a\?|kind_of\?|send|__send__|public_send)/n

    # モジュール m の `module` より後の文面。見分けるファイルでは、はじめの定義に印の関数を足す（意味論の moduleName）
    def marked(m)
      body = inner(m).delete_prefix("module")
      return body unless code.match?(TOLD) && modules(m.name).first.equal?(m)

      body.sub(/\A\s*#{m.name}(?!\w)/) { "#{_1}; def self.#{PREFIX}module = nil;" }
    end

    # 値を作らずに答えの決まる形。受け手のない `is_a?(M)` は、ast.rb が受け手のある形だけを読む
    def facts
      @nodes.grep(Prism::CallNode).each do |n|
        if %i[is_a? kind_of?].include?(n.name) && n.receiver.nil? && n.block.nil? && arguments(n).size == 1 && arguments(n)[0].is_a?(Prism::ConstantReadNode) && !method_names.intersect?(%i[is_a? kind_of?])
          @edits[n] = -> { "self.#{inner(n)}" }
        elsif n.name == :class && n.arguments.nil? && n.block.nil? && n.receiver.is_a?(Prism::ConstantReadNode) && module_name?(n.receiver) && functions(n.receiver.name).none?(:class) && !method_names.include?(:class)
          @edits[n] = -> { "Module#{PREFIX}v" }
        end
      end
      return unless modules(:Module).empty? && @nodes.grep(Prism::ClassNode).none? { |c| c.name == :Module } && !assigned.include?(:Module)

      @nodes.grep(Prism::ConstantReadNode).each { |n| @edits[n] = -> { "Module#{PREFIX}v" } if n.name == :Module && compared?(n) }
    end

    # トップレベルで先に定義したモジュールか、組み込みのモジュールの名前
    def module_name?(n) = BUILT_IN.include?(n.name) ? modules(n.name).empty? && !assigned.include?(n.name) : modules(n.name).any? && defined_before?(n)

    # ClassTreePass の関数が返すモジュールは、それを含むクラスより前に書いてある
    def defined_before?(n) = modules(n.name).all? { |m| @parent[@parent[m]].is_a?(Prism::ProgramNode) } && !assigned.include?(n.name) && (enclosing(n, Prism::DefNode)&.name.to_s.match?(/\A#{PREFIX}(?:ancestors|subclasses|included_modules|superclass|class_name|class_to_s|class_inspect)\z/) || modules(n.name).first.location.end_offset <= n.location.start_offset)

    # クラスの値に extend しうるなら、M === そのクラス が真になる（意味論のクラスの値は、extend したものを覚えていない）
    def extends_class?(name)
      @nodes.grep(Prism::CallNode).any? do |c|
        next false unless c.name == :extend && arguments(c).any? { |a| !a.is_a?(Prism::ConstantReadNode) || a.name == name }

        r = c.receiver
        !(r.is_a?(Prism::LocalVariableReadNode) && @nodes.grep(Prism::LocalVariableWriteNode).select { |w| w.name == r.name }.then { |ws| ws.any? && ws.all? { |w| w.value.is_a?(Prism::CallNode) && w.value.name == :new } })
      end
    end

    # include などにも使うモジュールで、値を比べるか表示するかにだけ使うもの。モジュールの関数を、値を受け手にして呼びうるなら違う
    def shown_only?(name)
      return false if CORE_NAMES.include?(name) || @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == name && value?(n) && !defined_before?(n) } || extends_class?(name)

      fs = functions(name)
      fs.none? { |f| %i[name to_s inspect === == != equal? class hash eql?].include?(f) } &&
        @nodes.grep(Prism::CallNode).none? { |c| c.receiver && fs.include?(c.name) && ![Prism::ConstantReadNode, Prism::SelfNode].any? { |k| c.receiver.is_a?(k) } } &&
        @nodes.of(Prism::SymbolNode, Prism::StringNode).none? { |x| fs.include?(x.unescaped.b.to_sym) }
    end

    # モジュール name の関数になりうる名前。`module_function`・`extend self` があれば、中の def 全部
    def functions(name)
      (@functions ||= {})[name] ||= begin
        ds = modules(name).flat_map { |m| descendants(m).select { |x| x.is_a?(Prism::DefNode) } }
        own = modules(name).any? { |m| descendants(m).any? { |x| x.is_a?(Prism::CallNode) && (x.name == :module_function || x.name == :extend) || x.is_a?(Prism::SingletonClassNode) } }
        outer = @nodes.grep(Prism::DefNode).select { |d| d.receiver.is_a?(Prism::ConstantReadNode) && d.receiver.name == name }
        ((own ? ds : ds.select(&:receiver)) + outer).map(&:name)
      end
    end

    def modules(name) = @nodes.grep(Prism::ModuleNode).select { |m| m.name == name }

    # 値として使うモジュールの名前か。受け手・include の引数・`module M` の M は除く
    def value?(n)
      return false unless n.is_a?(Prism::ConstantReadNode) && (BUILT_IN.include?(n.name) ? modules(n.name).empty? && !assigned.include?(n.name) : modules(n.name).any?)

      up = @parent[n]
      return false if [Prism::ModuleNode, Prism::ClassNode, Prism::ConstantPathNode, Prism::SingletonClassNode, Prism::DefNode, Prism::RescueNode, Prism::WhenNode].any? { |k| up.is_a?(k) }
      return false if up.is_a?(Prism::CallNode) && class_order?(up)
      return !(up.receiver.equal?(n) && up.name != :=== && !(BUILT_IN.include?(n.name) && %i[== name to_s inspect class].include?(up.name))) if up.is_a?(Prism::CallNode)

      c = @parent[up]
      !(up.is_a?(Prism::ArgumentsNode) && c.is_a?(Prism::CallNode) && (MIXINS.include?(c.name) || (%i[is_a? kind_of?].include?(c.name) && up.arguments.size == 1) || class_include?(c) || class_order?(c)))
    end

    # このファイルで代入する定数。`Kernel = Comparable` の後の Kernel は、組み込みのモジュールではない
    def assigned = @assigned ||= @nodes.select { |x| x.class.name.match?(/::Constant(?!Path)\w*(?:Write|Target)Node/) }.map(&:name)

    # `C.include?(M)`。ast.rb がそのまま読む
    def class_include?(c) = c.name == :include? && c.receiver.is_a?(Prism::ConstantReadNode) && (@nodes.grep(Prism::ClassNode).any? { |k| k.name == c.receiver.name } || core_class?(c.receiver.name))

    def core_class?(name) = CORE_NAMES.include?(name) && !assigned.include?(name) && Object.const_defined?(name) && Object.const_get(name).is_a?(Class)

    # `C < M`。両方が定数なら、ast.rb がそのまま読む
    def class_order?(c) = %i[< <= > >= <=>].include?(c.name) && [c.receiver, *arguments(c)].all?(Prism::ConstantReadNode)

    def mixes?(x, name) = x.is_a?(Prism::CallNode) && MIXINS.include?(x.name) && arguments(x).any? { |a| !a.is_a?(Prism::ConstantReadNode) && !a.is_a?(Prism::ConstantPathNode) && !a.is_a?(Prism::SelfNode) || (a.respond_to?(:name) && a.name == name) }

    def convertible?(name)
      return false if CORE_NAMES.include?(name)

      modules(name).all? do |m|
        @parent[@parent[m]].is_a?(Prism::ProgramNode) && m.constant_path.is_a?(Prism::ConstantReadNode) && statements(m).none? { |s| s.is_a?(Prism::CallNode) && (s.name == :module_function || (s.name == :extend && arguments(s).any?(Prism::SelfNode))) } &&
          descendants(m).none? { |x| x.is_a?(Prism::CallNode) && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && %i[new allocate superclass module_function].include?(x.name) }
      end
    end

    # モジュールとクラスの違いを聞くところ
    def ask(n)
      return class_of(n, n.receiver) if n.is_a?(Prism::CallNode) && n.name == :class && kind_helper?(n)
      return if kind_helper?(n) && !(n.is_a?(Prism::ConstantReadNode) && n.name == :Module)

      if n.is_a?(Prism::ConstantReadNode) && n.name == :Module
        raise GiveUp unless compared?(n)

        @edits[n] = -> { "Module#{PREFIX}v" }
      end
      raise GiveUp if n.is_a?(Prism::ConstantReadNode) && n.name == :Class && !compared?(n)
      raise GiveUp if n.is_a?(Prism::SymbolNode) && ASKS.include?(n.unescaped.to_sym) && !%w[method send].include?(n.unescaped) && called_name?(n)
      return unless n.is_a?(Prism::CallNode)

      r = n.receiver
      case n.name
      when :class then class_of(n, r)
      when :include? then raise GiveUp if class_include?(n) && arguments(n).any? { |a| a.is_a?(Prism::ConstantReadNode) && @names.include?(a.name) }
      when :new, :allocate
        made = made_constant(r)
        raise GiveUp if made && @names.include?(made.name)

        guard_class(r) unless r.nil? || (made && !kept_value?(made)) || r.is_a?(Prism::ConstantPathNode)
      when :superclass then class_only(n, r)
      when :method_defined? then guard_class(r) if @own_asked && r
      when :respond_to?, :send, :public_send, :__send__ then raise GiveUp if arguments(n)[0].then { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && ASKS.include?(a.unescaped.to_sym) }
      when :<, :<=, :>, :>=, :<=> then ordered(n, r)
      end
    end

    # 計算した値を入れた定数か（`K = [M].first`。中身が M かもしれない）。`K = Struct.new(:x)` などで作ったクラスは入れない
    def kept_value?(c)
      @kept ||= @nodes.of(Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantTargetNode).group_by(&:name)
      @kept.fetch(c.name, []).any? do |w|
        w.is_a?(Prism::ConstantTargetNode) || !(w.value.is_a?(Prism::CallNode) && %i[new define].include?(w.value.name))
      end
    end

    # `K` か、K がまだなければ例外になる `($f ? K : raise(NameError, …))`（DynamicDefPass）の K
    def made_constant(r)
      return r if r.is_a?(Prism::ConstantReadNode)

      c = r.body.body[0] if r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      return unless c.is_a?(Prism::IfNode) && c.predicate.is_a?(Prism::GlobalVariableReadNode) && c.statements&.body&.size == 1 && c.subsequent.is_a?(Prism::ElseNode)

      yes, no = c.statements.body[0], c.subsequent.statements&.body.to_a
      yes if yes.is_a?(Prism::ConstantReadNode) && no.size == 1 && no[0].is_a?(Prism::CallNode) && no[0].receiver.nil? && no[0].name == :raise && !method_names.include?(:raise)
    end

    # Symbol が、呼び出すメソッドの名前になりうるか。名前の値を使う呼び出しがなければ、ただの値
    def called_name?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::AliasMethodNode) || up.is_a?(Prism::ArgumentsNode) && BY_NAME.include?(@parent[up].name)

      @by_name ||= @nodes.of(Prism::CallNode, Prism::BlockArgumentNode).any? do |c|
        next !c.expression.nil? && !c.expression.is_a?(Prism::SymbolNode) if c.is_a?(Prism::BlockArgumentNode)

        BY_NAME.include?(c.name) && !enclosing(c, Prism::DefNode)&.name.to_s.start_with?("#{PREFIX}responds")
      end ? :yes : :no
      @by_name == :yes
    end

    BY_NAME = %i[send __send__ public_send method public_method respond_to? instance_method singleton_method to_proc inject reduce define_method define_singleton_method alias_method to_enum enum_for].freeze

    # KindPass が足した関数の中か
    def kind_helper?(n) = KindPass.added?(enclosing(n, Prism::DefNode)&.name)

    # 継承の関係の比較 `x < y`。モジュールは Object の子ではないので、クラスの値を比べるときは対象外で止める
    def ordered(n, r)
      raise GiveUp if r.nil? || [r, *arguments(n)].any? { |x| x.is_a?(Prism::ConstantReadNode) && @names.include?(x.name) }
      return if r.is_a?(Prism::ConstantReadNode) && arguments(n).all? { |x| x.is_a?(Prism::ConstantReadNode) || constant?(x) && !x.is_a?(Prism::SelfNode) }
      return if [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::ArrayNode].any? { |k| r.is_a?(k) } || (r.is_a?(Prism::CallNode) && %i[size length count + - * / %].include?(r.name) && !own_name?(r.name))

      @ordered << r
    end

    # このファイルが定義しうる名前（`def size`・`attr_reader :size`）
    def own_name?(name) = @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |x| (x.is_a?(Prism::DefNode) && x.name == name) || (x.is_a?(Prism::SymbolNode) && x.unescaped == name.to_s) }

    # ほかの書き換えを決めた後に、比べる値を包む
    def ordered_definition
      return if @ordered.empty?
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :class }

      @ordered.each do |r|
        was = @edits[r]
        @edits[r] = -> { "#{PREFIX}ordered(#{was ? instance_exec(&was) : inner(r)})" }
      end
      prepend_definitions { "def #{PREFIX}ordered(x); #{PREFIX}out_of_model(\"an order of classes and modules\") if x.class == Class; x; end;" }
    end

    # クラスだけが持つメソッドの受け手。クラスにしたモジュールの値なら、対象外で止める（CRuby では NoMethodError）
    def class_only(n, r)
      raise GiveUp if r.nil? || n.arguments || n.block || n.safe_navigation?

      guard_class(r) unless r.is_a?(Prism::ConstantReadNode) && !@values.include?(r.name) && !BUILT_IN.include?(r.name)
    end

    # クラスでなければ対象外で止める印を、式 r につける
    def guard_class(r)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| %i[class name].include?(d.name) }
      (@class_only ||= []) << r
    end

    def class_only_definition
      return if @class_only.nil?

      @class_only.each do |r|
        was = @edits[r]
        @edits[r] = -> { "#{PREFIX}class_only(#{was ? instance_exec(&was) : inner(r)})" }
      end
      prepend_definitions { "def #{PREFIX}class_only(x); #{PREFIX}out_of_model(\"a method of a class called on a module\") if x.class == Class && #{(@values | @names).map(&:to_s).inspect}.include?(x.name); x; end;" }
    end

    # 値が Module になりうる `===` の左の値は、Module なら対象外で止める
    def guarded_patterns
      patterns = @nodes.of(Prism::WhenNode, Prism::PinnedVariableNode, Prism::PinnedExpressionNode, Prism::CallNode).select { |n| pattern?(n) }
      return if patterns.empty?
      raise GiveUp unless patterns.all? { |n| n.is_a?(Prism::CallNode) && n.name != :=== && arguments(n).size == 1 && !arguments(n)[0].is_a?(Prism::SplatNode) && !heredocs_in?(n) }

      patterns.each do |n|
        a = arguments(n)[0]
        was = @edits[a]
        @edits[a] = -> { "#{PREFIX}not_module(#{was ? instance_exec(&was) : inner(a)})" }
      end
      prepend_definitions { "def #{PREFIX}not_module(x); #{PREFIX}out_of_model(\"Module as a pattern\") if x == Module#{PREFIX}v; x; end;" }
    end

    # `Module` を、比べるか表示するかだけに使うところか
    def compared?(n)
      up = @parent[n]
      return %i[== != name to_s inspect].include?(up.name) if up.is_a?(Prism::CallNode)

      c = @parent[up]
      up.is_a?(Prism::ArgumentsNode) && c.is_a?(Prism::CallNode) && (%i[== !=].include?(c.name) || (c.receiver.nil? && %i[p puts print].include?(c.name)))
    end

    # `x.class`。x がモジュールの値なら Module を返す
    def class_of(n, r)
      return if r.nil? || (r.is_a?(Prism::SelfNode) && !module_self?(n)) || only_rescued?(r) || (r.is_a?(Prism::GlobalVariableReadNode) && r.name == :$!)
      raise GiveUp if n.arguments || n.block || n.safe_navigation? || @nodes.grep(Prism::DefNode).any? { |d| d.name == :class }

      @edits[n] = -> { "#{PREFIX}module_or_class(#{text(r)})" }
      @asked_class = true
      @kept_class ||= !consumed?(n)
    end

    # `x.class` の値を、その場で文字列にするか比べるだけのところか
    def consumed?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[name to_s inspect == !=].include?(up.name)
    end

    # `x.class` の値が、`===` の左になりうるところ。意味論に Module というクラスはないので、`Module === x` は答えられない
    def pattern?(n)
      case n
      when Prism::WhenNode then n.conditions.any? { |c| loose?(c) }
      when Prism::PinnedVariableNode, Prism::PinnedExpressionNode then true
      when Prism::CallNode
        return false if kind_helper?(n)
        return n.receiver && loose?(n.receiver) if n.name == :===

        %i[grep grep_v any? all? none? one? slice_before slice_after is_a? kind_of?].include?(n.name) && arguments(n).any? { |a| loose?(a) }
      end
    end

    def loose?(x) = [Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::IntegerNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RangeNode, Prism::RegularExpressionNode, Prism::FloatNode].none? { |c| x.is_a?(c) }

    # self がモジュールになりうるところか。いちばん内側の class か module が、クラスにするモジュールか、モジュールも継承するクラス
    def module_self?(n)
      n = @parent[n] until n.nil? || n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
      n.is_a?(Prism::ModuleNode) && @names.include?(n.name) || (!n.nil? && %i[Object Kernel BasicObject Module].include?(n.name))
    end

    # 定数がまだないときにも呼ばれるので、名前で比べる
    def class_of_definition(names)
      return unless @asked_class
      guarded_patterns if @kept_class
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :name && d.receiver }

      prepend_definitions { "def #{PREFIX}module_or_class(x); k = x.class; k == Class && #{names.map(&:to_s).inspect}.include?(x.name) ? Module#{PREFIX}v : k; end;" }
    end

    # 例外の文面の `for class M` を `for module M` に戻す。どのクラスかわからない `Class` があれば、対象外で止める
    def messages(own)
      return if @nodes.none?(Prism::RescueNode) && @nodes.none?(Prism::RescueModifierNode)

      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::DefNode).any? { |n| n.is_a?(Prism::SymbolNode) ? n.unescaped == "message" : n.name == :message && !added_class?(n) }
      asked = @nodes.grep(Prism::CallNode).select { |n| n.name == :message && n.receiver && !n.safe_navigation? && n.arguments.nil? }
      # 自分で書いた文面は直さない。ほかの書き換えが足した関数の文面は、CRuby の文面と同じように直す
      raise GiveUp if own.any? && @nodes.grep(Prism::StringNode).any? { |n| !enclosing(n, Prism::DefNode)&.name.to_s.include?(PREFIX) && n.unescaped.b.match?(/for class|\bclass\s*\z|\bclass (?:#{own.join("|")})\b/n) }
      # 例外そのものを表示する所
      raise GiveUp if @nodes.of(Prism::LocalVariableReadNode, Prism::GlobalVariableReadNode).any? { |n| shown_error?(n) }
      return if asked.empty?

      asked.each { |n| @edits[n] = -> { "#{PREFIX}module_text(#{inner(n)})" } }
      stop = "t.include?(\"Class\") && t != \"wrong argument type Class (expected Module)\" || t.end_with?(\"for class Comparable\") || t.end_with?(\"for class Enumerable\") || t.end_with?(\"for class Kernel\")"
      prepend_definitions { "def #{PREFIX}module_text(t); return t unless t.is_a?(String); #{PREFIX}out_of_model(\"a message about a class or a module\") if #{stop}; t#{module_words(own)}; end;" }
    end

    # ほかの書き換えが足したクラスの `def message`。返すのは、ファイルに書いてある文面
    def added_class?(d) = enclosing(d, Prism::ClassNode)&.name.to_s.include?(PREFIX)

    # `for class M` を `for module M` に。M で始まる名前のクラスは、長い名前から先に分けて、そのままにする
    def module_words(own)
      longer = @nodes.grep(Prism::ClassNode).map { _1.name.to_s }.uniq.reject { own.include?(_1.to_sym) }.select { |c| own.any? { |m| c.start_with?(m.to_s) } }
      words = own.map { |m| [m.to_s, "module"] } + longer.map { |c| [c, "class"] }
      words.sort_by { |w, _| w.size }.inject(nil) do |inner, (w, kind)|
        ".split(\"for class #{w}\", -1)#{".map { |s| s#{inner} }" if inner}.join(\"for #{kind} #{w}\")"
      end
    end

    def shown_error?(n)
      return false unless rescue_variable?(n) || (n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$!)

      # 前の段が置いた `$__sr_1_e = $!`。その変数を読むところで決まる
      if (w = @parent[n]).is_a?(Prism::GlobalVariableWriteNode) && w.name.start_with?("$#{PREFIX}") && @parent[w].is_a?(Prism::StatementsNode)
        return @nodes.grep(Prism::GlobalVariableReadNode).any? { |x| x.name == w.name && !asked_part?(x) }
      end
      !asked_part?(n)
    end

    # 例外 n を、表示せずに中身を聞くだけか
    def asked_part?(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !%i[inspect to_s].include?(up.name) || noted?(n)
    end
  end
end
