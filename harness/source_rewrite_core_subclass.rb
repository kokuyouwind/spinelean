# frozen_string_literal: true

require_relative "source_rewrite_core_ivars"
require_relative "source_rewrite_core_singleton"

module SourceRewrite
  # `Array`・`Hash`・`String` を継承するクラスの書き換えのうち、値を作るときとインスタンス変数（docs/decisions/2026-12-24-super-inheritance.md）。
  # CorePass（source_rewrite_core.rb）の一部で、そのメソッドを使う。
  #
  #   class Page < Array                         def __sr_Page_initialize(__sr_self, xs, src); __sr_self.replace(__sr_array(xs)); __sr_ivars(__sr_self)[:src] = src; end
  #     def initialize(xs, src)
  #       super(xs); @src = src
  #     end
  #   end
  #   Page.new([1], "a")                         (t = __sr_tag_Page([]); __sr_Page_initialize(t, [1], "a"); t)
  #
  # インスタンス変数は、値（`equal?` で見分ける）ごとの Hash をグローバル変数の表に持つ。
  module CoreSubclass
    IVARS = "#{PREFIX}ivars".freeze
    EMPTY = { Array => "[]", Hash => "{}", String => "String.new" }.freeze
    # 例外の文面に、値のクラスの名前が入らないもの
    PLAIN_ERRORS = %i[KeyError IndexError StopIteration ZeroDivisionError].freeze
    # クラスの関数にできない名前
    CLASS_WORDS = (CoreSingletonPass::IMPLICIT + %i[superclass subclasses instance_methods]).freeze

    private

    # --- クラスの本体 ---

    # 継承したクラスの本体の文のうち、CorePass がほかのクラスでは読まないもの。扱ったら true
    def sub_member(n, d, out)
      return false unless @subs.key?(n.name)

      if d.is_a?(Prism::DefNode)
        if d.receiver.is_a?(Prism::SelfNode)
          raise GiveUp if CLASS_WORDS.include?(d.name) || !d.name.match?(/\A[a-z]\w*[?!]?\z/) || @class_functions.key?([n.name, d.name])
          raise GiveUp if native_class?(n.name, d.name)

          @class_functions[[n.name, d.name]] = d
        elsif d.name == :initialize && d.receiver.nil?
          raise GiveUp if @inits.key?(n.name)

          @inits[n.name] = CorePass::Method.new(n.name, d.name, d, nil, n)
        else return false
        end
      elsif d.is_a?(Prism::CallNode) && d.name == :attr_reader && d.receiver.nil? && d.arguments
        d.arguments.arguments.each do |a|
          raise GiveUp unless name_literal?(a)

          allowed!(n, a.unescaped.to_sym)
          @uses_ivars = true
          out << CorePass::Method.new(n.name, a.unescaped.to_sym, nil, nil, n, a.unescaped.to_sym)
        end
        @edits[d] = -> { "" }
      else return false
      end
      true
    end

    def native_class?(k, name) = core(k).respond_to?(name)

    # 継承したクラスが定義した each を、文面に出ないまま呼ぶものがないか。Array と Hash が自分で持たない Enumerable のメソッドと for は、each を呼ぶ
    def each_written?(k)
      base = BASE_CLASSES.find { |b| k <= b }
      return false if base.nil?

      by_each = Enumerable.instance_methods.select { |m| !base.method_defined?(m) || base.instance_method(m).owner.equal?(Enumerable) } + %i[zip to_set to_enum enum_for each_entry lazy]
      !code.match?(/\bSet\b|\bEnumerator\b/n) && @nodes.none? do |n|
        n.is_a?(Prism::ForNode) || (n.is_a?(Prism::CallNode) && (by_each.include?(n.name) || (n.name == :each && n.block.nil?))) || (n.is_a?(Prism::SymbolNode) && by_each.include?(n.unescaped.to_sym) && @parent[n].is_a?(Prism::BlockArgumentNode))
      end
    end

    BASE_CLASSES = [Array, Hash, String].freeze

    def sub_base(name) = BASE_CLASSES.find { |b| @subs[name] <= b }

    # --- インスタンス変数 ---

    def ivar(m, x)
      return object_ivar(m, x) unless @subs.key?(m.klass)
      raise GiveUp if code.match?(/\binstance_variable|\bMarshal\b/n)

      @uses_ivars = true
      # 凍結した値への代入は FrozenError になる
      raise GiveUp if !x.is_a?(Prism::InstanceVariableReadNode) && m.name != :initialize && code.match?(/\b(?:freeze|clone)\b/n)

      slot = "#{IVARS}(#{CorePass::SELF})[:#{x.name.to_s.delete_prefix("@")}]"
      @edits[x] = case x
                  when Prism::InstanceVariableReadNode then -> { slot }
                  when Prism::InstanceVariableWriteNode then -> { "(#{slot} = #{argument_text(x.value)})" }
                  when Prism::InstanceVariableOrWriteNode then -> { "(#{slot} || (#{slot} = #{argument_text(x.value)}))" }
                  when Prism::InstanceVariableAndWriteNode then -> { "(#{slot} && (#{slot} = #{argument_text(x.value)}))" }
                  when Prism::InstanceVariableOperatorWriteNode then -> { "(#{slot} = #{slot} #{x.binary_operator} (#{text(x.value)}))" }
                  else raise GiveUp
                  end
    end

    def ivar_helpers
      return [] unless @uses_ivars

      ["def #{IVARS}(r); e = $#{IVARS}.find { |v| v[0].equal?(r) }; if e.nil?; e = [r, {}]; $#{IVARS} << e; end; e[1]; end",
       "def #{PREFIX}ivars_to(r, c); $#{IVARS} << [c, #{IVARS}(r).merge({})]; c; end",
       "$#{IVARS} = []"]
    end

    # r を写した値 copy（文面）に、r のクラス k と、インスタンス変数を持たせる
    def tagged_copy(k, copy) = @uses_ivars ? "#{PREFIX}ivars_to(r, #{PREFIX}tag_#{k}(#{copy}))" : "#{PREFIX}tag_#{k}(#{copy})"

    # --- 値を作る ---

    # name の値を作るときに動く initialize。ファイルになければ nil
    def init_of(name) = @subs[name].ancestors.lazy.filter_map { |a| @inits.values.find { |m| core(m.klass).equal?(a) } }.first

    # `S.new(…)` を、空の値に initialize を呼ぶ形にする。書き換えたら true
    def new_with_init(n, name)
      m = init_of(name) or return false
      raise GiveUp if heredocs_in?(n) || n.safe_navigation?

      as = n.arguments&.arguments || []
      raise GiveUp unless accepts?(m, as)
      raise GiveUp if m.params&.keywords&.any? || m.params&.keyword_rest || as.any?(Prism::KeywordHashNode)

      t = temp
      @edits[n] = lambda do
        args = as.map { argument_text(_1) }
        args << text(n.block) if n.block.is_a?(Prism::BlockArgumentNode)
        "(#{t} = #{PREFIX}tag_#{name}(#{EMPTY[sub_base(name)]}); #{helper_name(m)}(#{[t, *args].join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}; #{t})"
      end
      true
    end

    # initialize の中の super
    def init_super(m, x)
      raise GiveUp unless @parent[x].is_a?(Prism::StatementsNode) && enclosing(x, Prism::DefNode).equal?(m.node) && !heredocs_in?(x)

      up = @subs[m.klass].superclass
      up = @inits.values.select { |i| up <= core(i.klass) }.max_by { |i| core(i.klass).ancestors.size }
      given = x.block || (m.params&.block&.name && "&#{m.params.block.name}")
      as = x.is_a?(Prism::SuperNode) ? x.arguments&.arguments || [] : passed_on(m)
      raise GiveUp if as.any?(Prism::KeywordHashNode)

      if up
        # 書かないブロックも渡る
        raise GiveUp if given.nil? && @nodes.any? { |c| c.is_a?(Prism::CallNode) && c.name == :new && c.block }
        raise GiveUp unless as.any?(String) ? as.none? { _1.start_with?("*") } && up.takes?(as.size) : accepts?(up, as)

        return @edits[x] = lambda do
          args = as.map { |a| a.is_a?(String) ? a : argument_text(a) }
          args << (given.is_a?(String) ? given : text(given)) if given.is_a?(String) || given.is_a?(Prism::BlockArgumentNode)
          "#{helper_name(up)}(#{[CorePass::SELF, *args].join(", ")})#{" #{text(given)}" if given.is_a?(Prism::BlockNode)}"
        end
      end
      # 組み込みの initialize はブロックを使う（Array と Hash）
      base = sub_base(m.klass)
      unless base.equal?(String)
        raise GiveUp if given && !(base.equal?(Array) && given.is_a?(Prism::BlockNode) && as.size == 1)
        raise GiveUp if given.nil? && @nodes.any? { |c| c.is_a?(Prism::CallNode) && c.name == :new && c.block && c.receiver.is_a?(Prism::ConstantReadNode) && @subs.key?(c.receiver.name) }
      end
      splat = as[0] if as.size == 1 && ((as[0].is_a?(String) && as[0].match?(/\A\*\w/)) || (as[0].is_a?(Prism::SplatNode) && as[0].expression.is_a?(Prism::LocalVariableReadNode)))
      raise GiveUp if splat.nil? && as.any? { |a| a.is_a?(Prism::SplatNode) || (a.is_a?(String) && a.start_with?("*")) }

      @arrays = true if base.equal?(Array)
      @edits[x] = lambda do
        next base_init_splat(base, splat.is_a?(String) ? splat.delete_prefix("*") : splat.expression.slice) if splat

        base_init(base, as.map { |a| a.is_a?(String) ? a : argument_text(a) }, given.is_a?(Prism::BlockNode) ? " #{text(given)}" : nil) || "#{PREFIX}out_of_model(\"super in initialize with #{as.size} arguments\")"
      end
      raise GiveUp if splat.nil? && base_init(base, as.map { "x" }, nil).nil?
    end

    # 組み込みの initialize と同じに中身を変える文面。引数の数が合わなければ nil
    def base_init(base, args, body)
      me = CorePass::SELF
      case [base.name, args.size]
      when ["Array", 0] then "#{me}.clear"
      when ["Array", 1] then body ? "#{me}.replace(Array.new(#{args[0]})#{body})" : "#{me}.replace(#{PREFIX}array(#{args[0]}))"
      when ["Array", 2] then "#{me}.replace(Array.new(#{args.join(", ")}))"
      when ["String", 0] then "nil"
      when ["String", 1] then "#{me}.replace(#{args[0]})"
      when ["Hash", 0] then "(#{me}.default = nil)"
      when ["Hash", 1] then "(#{me}.default = #{args[0]})"
      end
    end

    # `super(*r)`。r は配列
    def base_init_splat(base, r)
      max = base.equal?(Array) ? 2 : 1
      (0..max).map { |n| "#{r}.size == #{n} ? #{base_init(base, Array.new(n) { |i| "#{r}[#{i}]" }, nil)} : " }.join.then { "(#{_1}raise(ArgumentError, \"wrong number of arguments (given \#{#{r}.size}, expected 0..#{max})\"))" }
    end

    # --- クラスの関数 ---

    # `def self.f` を、トップレベルのメソッドにする
    def class_function(key, d)
      name, = key
      raise GiveUp if @subs.any? { |k, c| k != name && c < @subs[name] }

      inside = descendants(d) - [d, d.receiver]
      raise GiveUp if inside.any? { |x| x.is_a?(Prism::DefNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.class.name.match?(/InstanceVariable|ClassVariable|AliasMethod|UndefNode|SingletonClass/) }

      inside.each do |x|
        next unless x.is_a?(Prism::CallNode) && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode))

        if x.name == :new then sub_new(x, name)
        elsif @class_functions.key?([name, x.name]) then class_function_call(x, name)
        elsif x.receiver || native_class?(name, x.name) && !Object.private_method_defined?(x.name) then raise GiveUp
        else raise GiveUp unless Object.private_method_defined?(x.name) || @nodes.any? { |o| o.is_a?(Prism::DefNode) && o.name == x.name && enclosing(o, Prism::ClassNode, Prism::ModuleNode).nil? }
        end
      end
      raise GiveUp if inside.any? { |x| x.is_a?(Prism::SelfNode) && !(@parent[x].is_a?(Prism::CallNode) && @parent[x].receiver.equal?(x) && @edits[@parent[x]]) }

      at = d.name_loc.end_offset
      @edits[d] = -> { "def #{function_name(*key)}".b + render(at, d.location.end_offset, [d.parameters, d.body].compact) }
    end

    def function_name(klass, name) = "#{PREFIX}#{klass}_c_#{SourceRewrite.plain_name(name)}"

    def class_function_call(n, klass)
      raise GiveUp if heredocs_in?(n) || n.safe_navigation?

      after = n.message_loc.end_offset
      @edits[n] = -> { "#{function_name(klass, n.name)}".b + render(after, n.location.end_offset, [n.arguments, n.block].compact) }
    end

    # `r.merge(…)` などの、受け手と同じクラスの値を返す組み込みのメソッド
    def like_helper
      return [] unless @likes

      @likes = false
      ["def #{PREFIX}like(r, c) = #{sub_order.map { |k| "#{PREFIX}is_#{k}(r) ? #{tagged_copy(k, "c")} : " }.join}c"]
    end
  end
end
