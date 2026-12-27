# frozen_string_literal: true

require_relative "source_rewrite_lazy"

module SourceRewrite
  # 組み込みのクラス・モジュールの名前を書いて呼ぶメソッドの残り（docs/decisions/2026-12-27-core-calls.md）。
  # 関数は library_sources/core_calls.rb。
  #
  #   Array[1, *xs]            ([1, *xs])
  #   Array.try_convert(x)     __sr_try_array(x)
  #   Complex.polar(r, t)      __sr_complex_polar(r, t)
  #   Regexp.linear_time?(re)  __sr_linear(re)
  #   Encoding.find("utf-8")   __sr_find_encoding("utf-8")
  #   Warning[:deprecated]     __sr_warning(:deprecated)
  #   Integer.allocate         raise(TypeError, "allocator undefined for Integer")
  #   Row.eql?(x)              (Row == (x))
  class CoreCallPass < Pass
    include Prelude
    include DefinedNames

    # [クラス, メソッド, 引数の数] => 関数。値が配列なら、2つ目は、省いた引数の文面
    FUNCTIONS = {
      [:Integer, :sqrt, 1] => :int_sqrt,
      [:Complex, :rect, 1] => [:complex_rect, "0"], [:Complex, :rect, 2] => :complex_rect,
      [:Complex, :rectangular, 1] => [:complex_rect, "0"], [:Complex, :rectangular, 2] => :complex_rect,
      [:Complex, :polar, 1] => [:complex_polar, "0"], [:Complex, :polar, 2] => :complex_polar,
      [:Regexp, :linear_time?, 1] => :linear,
      [:Encoding, :find, 1] => :find_encoding,
      [:Warning, :[], 1] => :warning, [:Warning, :[]=, 2] => :warning_set
    }.freeze
    # 変換のメソッド => [関数, そのメソッドを定義したファイルでの関数]
    CONVERTS = { Array: [:to_ary, :try_array, :try_array_of], Hash: [:to_hash, :try_hash, :try_hash_of], String: [:to_str, :try_string, :try_string_of] }.freeze
    # `new` も `allocate` もないクラス
    UNALLOCATED = %i[Integer Float Symbol NilClass TrueClass FalseClass Rational Complex].freeze
    WARNINGS = "{ deprecated: false, experimental: true, performance: false, strict_unused_block: false }"
    CLASSES = (FUNCTIONS.keys.map(&:first) + CONVERTS.keys + UNALLOCATED + [:Random]).uniq.freeze
    # 足す関数が呼ぶ組み込みのメソッド
    USES = %i[real imaginary to_i source options chars gsub include? join push pop downcase respond_to? key? merge odd? * / <= to_s class == cos sin].freeze

    def self.pieces = @pieces ||= Pieces.new("core_calls.rb")

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| constant_call?(n) }
      return if calls.empty? || helpers_redefined? || code.match?(/\bBasicObject\b/n) || method_names.include?(:class) || @root.statements.body.empty? || core_changed?

      @used = []
      calls.each { |n| rewrite(n, n.receiver.name, n.arguments&.arguments || []) }
      return if @used.empty?

      prepend_definitions do
        defs = CoreCallPass.pieces.functions
        text = Pieces.closure(defs, @used.map { :"#{PREFIX}#{_1}" }).map { Pieces.line(defs[_1]) }.join.b
        @used.any? { _1.start_with?("warning") } ? "$#{PREFIX}warnings = #{WARNINGS}; #{text}" : text
      end
    end

    def constant_call?(n)
      core_name?(n.receiver) && !n.safe_navigation? && !n.block && !heredocs_in?(n) &&
        (CLASSES.include?(n.receiver.name) ? own_class?(n.receiver.name, n.name) : n.name == :eql? && plain_class?(n.receiver.name))
    end

    # `K` か `::K`
    def core_name?(r) = r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode) && r.parent.nil?
    # 組み込みのクラス k の、クラスのメソッド name が、CRuby のもののままか
    def own_class?(k, name)
      return false if constants.include?(k)

      (@class_functions ||= @nodes.of(Prism::DefNode, Prism::AliasMethodNode).select { |d| class_function?(d) }.map { |d| d.is_a?(Prism::DefNode) ? d.name : (d.new_name.is_a?(Prism::SymbolNode) ? d.new_name.unescaped.to_sym : nil) })
        .none? { |f| f.nil? || f == name } && !code.match?(/\bdefine_singleton_method\b|\bsingleton_class\b|\b#{k}\s*\.\s*(?:extend|instance_eval|class_eval|class_exec|instance_exec)\b/n)
    end

    # クラスの値のメソッドになりうる def か。ふつうのクラスの本体の、受け手のない def だけが、そうでないとわかる
    def class_function?(d)
      return true if d.is_a?(Prism::DefNode) && d.receiver

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode, Prism::DefNode)
      !(c.is_a?(Prism::ClassNode) && !%i[Object Class Module Kernel].include?(c.name)) && !(c.is_a?(Prism::ModuleNode) && c.name != :Kernel && !code.match?(/\b(?:extend|include|prepend)\b/n))
    end

    # このファイルが代入するか、クラス・モジュールの中で定義する定数の名前
    def constants
      @constants ||= @nodes.flat_map do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          top = @parent[@parent[n]].is_a?(Prism::ProgramNode) && n.is_a?(Prism::ClassNode)
          top && n.constant_path.is_a?(Prism::ConstantReadNode) ? [] : [n.name]
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantPathTargetNode then [n.name]
        when Prism::ConstantPathWriteNode then [n.target.name]
        else []
        end
      end
    end

    # 足す関数が呼ぶメソッドを、組み込みのクラスに定義し直しているか
    def core_changed?
      @nodes.grep(Prism::DefNode).any? { |d| USES.include?(d.name) && d.receiver.nil? && (c = owner_class(d)) && CORE_NAMES.include?(c.name) && !stand_in?(c) }
    end

    # トップレベルで1度だけ定義した、`==` も `eql?` も持たないクラス
    def plain_class?(k)
      cs = @nodes.grep(Prism::ClassNode).select { _1.name == k }
      cs.size == 1 && !constants.include?(k) && !method_names.intersect?(%i[eql? == method_missing])
    end

    def use(n, name, *as)
      @used |= [name]
      @edits[n] = -> { "#{PREFIX}#{name}(#{as.map { _1.is_a?(String) ? _1 : text(_1) }.join(", ")})" }
    end

    # 既定のエンコーディングを変えうるか、Warning を値として使うか。どちらも、書いた先がこの段から見えない
    def changed_state?(k)
      return @nodes.of(Prism::CallNode, Prism::CallTargetNode).any? { |n| %i[default_external= default_internal=].include?(n.name) && !(n.is_a?(Prism::CallNode) && n.arguments&.arguments&.first.is_a?(Prism::NilNode) && n.name == :default_internal=) } || code.match?(/[:"']default_\w+ternal=/n) if k == :Encoding

      # `warn(…, category: :deprecated)` は、Warning の値で出すかを決める
      k == :Warning && (code.match?(/\bcategory:/n) || @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |c| c.name == :Warning && !(@parent[c].is_a?(Prism::CallNode) && @parent[c].receiver.equal?(c)) })
    end

    def rewrite(n, k, as)
      return if (@changed_state ||= {}).fetch(k) { @changed_state[k] = changed_state?(k) }

      as = as.flat_map { |a| a.is_a?(Prism::SplatNode) && a.expression.is_a?(Prism::ArrayNode) ? a.expression.elements : [a] }
      return array(n) if k == :Array && n.name == :[] && as.none? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || a.is_a?(Prism::SplatNode) && a.expression.nil? }
      return if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      if (f = FUNCTIONS[[k, n.name, as.size]]) then use(n, *(f.is_a?(Array) ? [f[0], *as, f[1]] : [f, *as]))
      elsif k == :Integer && n.name == :sqrt then use(n, :int_sqrt, *as) # 引数の数の例外は、関数が出す
      elsif n.name == :try_convert && as.size == 1 then try_convert(n, k, as[0])
      elsif k == :Hash && n.name == :[] && as.size == 1 && @src.include?("to_ary") && !method_names.include?(:to_hash) then use(n, :hash_pairs, as[0])
      elsif n.name == :eql? && as.size == 1 then @edits[n] = -> { "(#{n.receiver.slice} == (#{text(as[0])}))" }
      elsif n.name == :allocate && as.empty? && %i[Rational Complex].include?(k) then @edits[n] = -> { "raise(NoMethodError, \"undefined method 'allocate' for class #{k}\")" }
      elsif n.name == :allocate && as.empty? && UNALLOCATED.include?(k) then @edits[n] = -> { "raise(TypeError, \"allocator undefined for #{k}\")" }
      # どちらも外から渡す列から作る（source_rewrite_random_draws.rb）。種を決めた Random.bytes だけは、列が決まる
      elsif k == :Random && n.name == :urandom && as.size == 1 && !code.match?(/\bsrand\b/n) then urandom(n, as[0])
      elsif k == :Encoding && as.empty? && n.name == :default_external then @edits[n] = -> { "Encoding::UTF_8" }
      elsif k == :Encoding && as.empty? && n.name == :default_internal then @edits[n] = -> { "nil" }
      elsif k == :Encoding && n.name == :default_internal= && as[0].is_a?(Prism::NilNode) then @edits[n] = -> { "nil" }
      elsif k == :Warning && n.name == :categories && as.empty? then @edits[n] = -> { "%i[deprecated experimental performance strict_unused_block].freeze" }
      end
    end

    def array(n)
      as = n.arguments&.arguments || []
      @edits[n] = -> { "([#{as.map { text(_1) }.join(", ")}])" }
    end

    # 大きすぎる数の例外の文が Random.bytes と違うので、小さな数のリテラルのほかは関数で調べる
    def urandom(n, x)
      small = x.is_a?(Prism::IntegerNode) && x.value.abs < 2**31
      @used |= [:random_size] unless small
      @edits[n] = -> { "Random.bytes(#{small ? text(x) : "#{PREFIX}random_size(#{text(x)})"})" }
    end

    def try_convert(n, k, x)
      if k == :Regexp
        return use(n, :try_regexp, x) if method_names.include?(:to_regexp)

        return
      end
      to, plain, strict = CONVERTS[k]
      use(n, method_names.intersect?([to, :method_missing]) || code.match?(/\brespond_to_missing\?/n) ? strict : plain, x) if to
    end
  end

  # `Kernel.puts x` を `puts x` にする。同じ名前のメソッドを自作のクラスが定義していれば、main で作った lambda の `$__sr_kernel_puts_1.call(x)` を通す。
  # main からも自作のものが見えれば、しない。OwnNamePass と TopNamePass が自作のものの名前を変えた後にも、もう一度使う
  class KernelCallPass < Pass
    include Prelude

    NAMES = %i[Array Complex Float Hash Integer Rational String abort at_exit block_given? catch exit fail format gets lambda loop p pp print printf proc
               putc puts raise rand readline readlines sleep sprintf srand throw warn].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| NAMES.include?(n.name) && kernel?(n.receiver) && !n.safe_navigation? && !heredocs_in?(n) }
      # `printf` は、後の段が `print(format(…))` にする
      calls.reject! { |n| n.name == :printf } if method_names.intersect?(%i[format sprintf print])
      return if calls.empty? || code.match?(/\bBasicObject\b|\brefine\b/n) || @nodes.of(Prism::ModuleNode, Prism::ConstantWriteNode).any? { |n| n.name == :Kernel && !@parent[@parent[n]].is_a?(Prism::ProgramNode) }

      return if kernel_changed? || core_owner?(calls.map(&:name))

      @used = {}
      calls.each { |n| method_names.include?(n.name) ? by_main(n) : bare(n) }
      prepend_definitions { @used.map { |(m, size), name| (ps = Array.new(size) { "a#{_1}" }.join(", ")) && "#{name} = lambda {#{" |#{ps}|" if size > 0} #{m}(#{ps}) };" }.join(" ") } unless @used.empty?
    end

    # Kernel 自身のメソッドを定義し直しうるか
    def kernel_changed?
      code.match?(/\bdef\s+(?:::)?Kernel\s*\.|<<\s*(?:::)?Kernel\b|\bKernel\s*\.\s*(?:singleton_class|define_singleton_method|extend|instance_eval|class_eval|module_eval|instance_exec|class_exec|module_exec)\b/n)
    end

    # 開き直すか継承する組み込みのクラスが、同じ名前の自分のメソッドを持つか（`Thread#raise`・`IO#puts`・`Random#rand`）
    def core_owner?(names)
      @nodes.grep(Prism::ClassNode).flat_map { |c| [c.constant_path, c.superclass] }.any? do |c|
        next unless c.respond_to?(:name) && (c.name == :StringIO || CORE_NAMES.include?(c.name) && Object.const_defined?(c.name)) && (k = c.name == :StringIO ? IO : Object.const_get(c.name)).is_a?(Class)

        names.any? { |m| (k.method_defined?(m) || k.private_method_defined?(m)) && k.instance_method(m).owner != Kernel }
      end
    end

    # `Kernel.puts -1` は、puts という変数があると、括弧がなければ引き算になる
    def bare(n)
      if n.arguments && n.opening_loc.nil? && locals.include?(n.name)
        given = n.block.is_a?(Prism::BlockArgumentNode)
        return @edits[n] = -> { "#{n.name}(#{text(n.arguments)}#{", #{text(n.block)}" if given})#{" #{text(n.block)}" if n.block && !given}" }
      end

      @edits[n] = -> { "#{n.name}#{"()" if n.arguments.nil? && n.opening_loc.nil?}#{render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes - [n.receiver])}" }
    end

    # 変数の名前
    def locals = @locals ||= @nodes.grep(Prism::LocalVariableReadNode).map(&:name) | @nodes.flat_map { |n| n.respond_to?(:locals) ? n.locals : [] }

    # 自作のクラスの中では、同じ名前の自作のメソッドを呼んでしまうので、self が main の lambda を通す
    def by_main(n)
      as = n.arguments&.arguments || []
      return if n.block || %i[block_given? gets readline readlines].include?(n.name) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || !only_in_classes?(n.name)

      name = @used[[n.name, as.size]] ||= "$#{PREFIX}kernel_#{n.name}_#{as.size}"
      @edits[n] = -> { "#{name}.call(#{as.map { text(_1) }.join(", ")})" }
    end

    # name を定義するのが、main のクラス（Object）とその祖先にならない、自作のクラス・モジュールの def だけか
    def only_in_classes?(name)
      return false if code.match?(/\b(?:define_method|alias_method|attr_\w+|alias|class_eval|instance_eval)\b.*\b#{name}\b/n)

      mixed = @nodes.grep(Prism::CallNode).any? { |c| %i[include extend prepend].include?(c.name) && (c.receiver || enclosing(c, Prism::ClassNode, Prism::ModuleNode).nil?) }
      @nodes.grep(Prism::DefNode).select { _1.name == name }.all? do |d|
        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        c && !CORE_NAMES.include?(c.name) && (c.is_a?(Prism::ClassNode) || !mixed || d.receiver)
      end
    end

    def kernel?(r) = r.is_a?(Prism::ConstantReadNode) && r.name == :Kernel || r.is_a?(Prism::ConstantPathNode) && r.parent.nil? && r.name == :Kernel
  end
end
