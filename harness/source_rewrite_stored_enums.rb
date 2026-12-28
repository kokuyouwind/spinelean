# frozen_string_literal: true

require_relative "source_rewrite_enum_blockless"
require_relative "source_rewrite_hidden_class"

module SourceRewrite
  # 組み込みの値のブロックなしの `h.map`・`a.find_index`・`h.each_value` などが返す Enumerator のうち、意味論も BlocklessPass も
  # 読まないもの（docs/decisions/2026-12-25-stored-enumerators.md）。
  #
  # 受け手とメソッドの名前を覚えて、ブロックを渡されたら元のメソッドを呼ぶ、ふつうのクラスのオブジェクトにする。
  #
  #   e = h.map          →   e = __sr_stored_1(h)
  #   e.with_index { … }     def __sr_stored_1(r) = r.is_a?(Hash) ? Stored__sr_v.new(r, :map) : r.map
  #
  # `a.sort_by(&b)` の b が nil のときも、ブロックなしと同じ。b が変数なら、動かすときに分ける。
  #
  # 代わりのクラスにないメソッドを呼んだら、意味論の対象外で止まる。
  class StoredEnumPass < BlocklessPass
    include HiddenClass

    # `__sr_` のある名前なので、意味論は、定義のないメソッドを NoMethodError ではなく対象外にする（Eval.lean の isMadeName）
    KLASS = "Stored#{PREFIX}v"
    # 書き換えた文面にある印（harness/ast.rb の handed_text）
    MARK = "def #{PREFIX}stored_"

    # 値を1つずつ渡し、BlocklessPass が諦めたときに残る名前
    LEFT = (BlocklessPass::NAMES - BlocklessPass::OWN).freeze
    CHANGES = %i[map! collect! select! filter! reject! keep_if delete_if].freeze
    ARRAY = (LEFT + CHANGES + %i[sort_by! bsearch bsearch_index rfind]).freeze
    HASH = (LEFT - ARRAY_ONLY + CHANGES - %i[map! collect!] + %i[map collect select filter reject each_pair each_key each_value transform_values transform_values! transform_keys transform_keys!]).freeze
    RANGE = (LEFT - ARRAY_ONLY + %i[bsearch]).freeze
    # 意味論が、配列・Hash・整数の Range だけ読むもの。ほかの Enumerable（このファイルのクラスのオブジェクトなど）に使う
    WALKS = %i[each_with_index each_slice each_cons each_entry reverse_each].freeze
    # 代わりのクラスの with_index・each_with_index も、ブロックなしなら代わりのクラスのオブジェクトになる
    NAMES = (ARRAY | HASH | RANGE | WALKS).freeze
    HASH_ONLY = (HASH - ARRAY).freeze
    # Hash が、キーと値を2つの値として渡すもの
    PAIRS = %i[select filter reject select! filter! reject! keep_if delete_if].freeze
    # ブロックの値を比べるもの。集めるだけなら、受け手をそのまま回す（nil は、意味論が比べられない）
    KEYED = %i[sort_by minmax_by].freeze
    # `size` が nil のもの
    UNSIZED = (SEARCHES + %i[bsearch bsearch_index rfind]).freeze
    # 回すと受け手が変わるもの
    CHANGING = (CHANGES + %i[sort_by! transform_values! transform_keys!]).freeze

    CHANGED = "@changing"

    # 次の値の場所が、受け手の長さや前に読んだ値で変わるもの
    UNSTEADY = %i[reverse_each rfind bsearch bsearch_index each_slice each_cons].freeze
    # 配列や Hash を書き換えるメソッド（名前が `!` で終わるものも）と、メソッドの名前が見えない呼び出し
    MUTATORS = %i[<< []= push append pop shift unshift prepend insert concat clear replace delete delete_at delete_if keep_if fill store update
                  compare_by_identity rehash initialize_copy send public_send __send__ method public_method instance_method].freeze

    # Enumerator そのもののクラスや、中身を見せるもの
    SHOWN = /\b(?:respond_to\?|instance_of\?|instance_variables?|methods|Marshal|BasicObject|method_missing)|(?:Enumerator|Enumerable)\s*===|when\s+Enumer/n

    # 代わりのクラスのメソッド。ブロックの値は、元のメソッドに返す（`map` なら集める）。集めるだけの `to_a` などは nil を返す
    METHODS = {
      with_index: "def with_index(from = :__sr_unset); given = from; from = 0 if from == :__sr_unset; __sr_out_of_model(\"with_index from a value other than an Integer\") unless from.nil? || from.is_a?(Integer); " \
                  "return(Stored__sr_v.new(self, 'with_index', given)) unless block_given?; " \
                  "i = from.nil? ? -1 : from - 1; __sr_walk { |x| i += 1; yield(x, i) }; end",
      each_with_index: "def each_with_index; return(Stored__sr_v.new(self, 'each_with_index', nil)) unless block_given?; i = -1; __sr_walk { |x| i += 1; yield(x, i) }; end",
      with_object: "def with_object(memo); __sr_out_of_model(\"with_object without a block\") unless block_given?; __sr_walk { |x| yield(x, memo) }; memo; end",
      each_with_object: "def each_with_object(memo); __sr_out_of_model(\"each_with_object without a block\") unless block_given?; __sr_walk { |x| yield(x, memo) }; memo; end",
      to_a: "def to_a; return(@from.to_a.dup) if %w[#{KEYED.join(" ")}].include?(@name); out = []; __sr_walk { |x| out.push(x); nil }; out; end",
      entries: "def entries = to_a",
      count: "def count; __sr_out_of_model(\"count with a block\") if block_given?; to_a.size; end",
      first: "def first(n = nil); __sr_out_of_model(\"first of a method that changes its receiver\") if #{CHANGED}; " \
             "return(n.nil? ? to_a[0] : to_a.first(n)) if !@own; __sr_out_of_model(\"first with a count other than a positive Integer\") unless n.nil? || (n.is_a?(Integer) && n > 0); " \
             "out = []; __sr_walk { |x| return(x) if n.nil?; out.push(x); return(out) if out.size == n; nil }; n.nil? ? nil : out; end",
      sum: "def sum(from = 0); __sr_out_of_model(\"sum with a block\") if block_given?; return(to_a.sum(from)) unless @own || #{CHANGED}; " \
           "__sr_walk { |x| __sr_out_of_model(\"sum of values other than Integers\") unless x.is_a?(Integer); from += x; nil }; from; end",
      include?: "def include?(x) = #{CHANGED} || @own ? __sr_out_of_model(\"include? of this Enumerator\") : to_a.include?(x)",
      size: "def size; return(nil) if %w[#{UNSIZED.join(" ")}].include?(@name); return(@from.size) if @from.is_a?(Array) || @from.is_a?(Hash) || @from.is_a?(Stored__sr_v); " \
            "__sr_out_of_model(\"the size of this Enumerator\") unless @from.is_a?(Range) && @from.begin.is_a?(Integer) && @from.end.is_a?(Integer) && !%w[#{WALKS.join(" ")}].include?(@name); @from.size; end",
      next: "def next; x = peek; @at += 1; __sr_out_of_model(\"next of a method that changes its receiver\") if @at > 1 && #{CHANGED}; x; end",
      peek: "def peek; __sr_out_of_model(\"peek of a method that changes its receiver\") if @at > 0 && #{CHANGED}; @items = __sr_items if @items.nil?; raise(StopIteration, \"iteration reached an end\") if @at >= @items.size; @items[@at]; end",
      rewind: "def rewind; @items = nil; @at = 0; self; end",
      __sr_items: "def __sr_items; __sr_out_of_model(\"next of this Enumerator\") if @own || (@from.is_a?(Stored__sr_v) && @changing); return(to_a) unless #{CHANGED}; " \
                  "@name == 'transform_values!' ? @from.values : @name == 'transform_keys!' ? @from.keys : @from.to_a.dup; end"
    }.merge(%i[map collect flat_map select filter reject find detect any? all? none? each_slice each_cons group_by partition min_by max_by sort_by].to_h do |m|
      slices = %i[each_slice each_cons].include?(m)
      # `each_slice` などは、元の Enumerator を返す。元のメソッドには、渡したブロックの値が返る
      stops = slices ? "@pairs || #{CHANGED} || @searches" : m == :map || m == :collect || m == :flat_map ? CHANGED : "@pairs || #{CHANGED}"
      # 自作の each は途中で印字などをするかもしれないので、値を集めてから回す形にできるのは、組み込みの値だけ
      own = m == :map || m == :collect ? "if @own; out = []; __sr_walk { |x| out.push(@pairs ? yield(x[0], x[1]) : yield(x)); nil }; return(out); end; " : "__sr_out_of_model(\"#{m} of an Enumerator of an object\") if @own; "
      [m, "def #{m}#{"(n)" if slices}; __sr_out_of_model(\"#{m} of this Enumerator\") if !block_given? || #{stops}; #{own}to_a.#{m}#{"(n)" if slices} { |x| #{%i[map collect flat_map].include?(m) ? "@pairs ? yield(x[0], x[1]) : yield(x)" : "yield(x)"} }#{"; self" if slices}; end"]
    end).freeze
    # 配列や Hash を書き換えるファイルで代わりに使うもの。CRuby は、次の値を聞かれたときに受け手のいまの中身を読む。`peek` で読んだ値は、
    # 後で書き換えても変わらない
    LIVE = {
      next: "def next; x = peek; @seen = nil; @at += 1; __sr_out_of_model(\"next of a method that changes its receiver\") if @at > 1 && #{CHANGED}; x; end",
      peek: "def peek; return(@seen[0]) unless @seen.nil?; raise(StopIteration, \"iteration reached an end\") if @done; __sr_out_of_model(\"peek of a method that changes its receiver\") if @at > 0 && #{CHANGED}; xs = __sr_items; " \
            "if @at >= xs.size; @done = true; raise(StopIteration, \"iteration reached an end\"); end; @seen = [xs[@at]]; @seen[0]; end",
      rewind: "def rewind; @seen = nil; @done = false; @at = 0; self; end",
      __sr_items: METHODS[:__sr_items].sub("; ", "; __sr_out_of_model(\"next of this Enumerator in a program that changes collections\") unless @steady; ")
    }.freeze
    # 集めてから回すメソッドのブロックの後で、受け手が変わっていないことを確かめる
    SAME = "def __sr_same(xs, v); __sr_out_of_model(\"changing the receiver of an Enumerator while iterating\") unless to_a.eql?(xs); v; end"
    NEEDS = { next: [:peek], peek: %i[to_a __sr_items] }.freeze

    private

    def plan
      # 代わりのクラスは `handed` の名前のメソッドを持てないので、それをすぐに呼ぶものは置き換えない
      calls = @nodes.grep(Prism::CallNode).select { |n| stored?(n) && !((up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && handed.include?(up.name) && METHODS.key?(up.name)) }
      passed = @nodes.grep(Prism::CallNode).select { |n| passed?(n) }
      # 代わりのクラスの each は、キーと値を1つずつ渡す。後の段は、必須でない引数のブロックを、値を1つ渡されるものと読む
      return if calls.any? { |n| PAIRS.include?(n.name) && CHANGES.include?(n.name) } && loose_each?
      return if calls.empty? && passed.empty? || code.match?(REFLECT) || code.match?(MOVED) || original.match?(SHOWN) || reopened? || passes_to_each? || helpers_redefined?
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == :yield } || code.match?(/(?:\bdef\s+(?:\w+\.)?|:|\balias\s+)rewind\b/n)

      # `e.each(&:odd?)` があると、代わりのクラスは `each` を持てない。ほかのメソッドも呼ばないなら、置き換えても読めるものは増えない
      return if handed.include?(:each) && @nodes.grep(Prism::CallNode).none? { |n| n.receiver && METHODS.key?(n.name) && !handed.include?(n.name) && !calls.include?(n) && !passed.include?(n) }

      names = (calls + passed).map(&:name).uniq
      # 組み込みのクラスのメソッドを、このファイルが定義し直しているか
      return if (names + [:each]).any? { |m| defs_of(m).any? { |d| (c = container(d)).is_a?(Prism::ClassNode) && CORE_NAMES.include?(c.name) } }

      @pushes = {}.compare_by_identity
      @stops = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, EXTERNAL) } && !(no_outer_mutation?([]) && fixed_ivars? && !loop_value?)
      hide_classes({ KLASS => "Enumerator" }, [KLASS], shown: false)
      asked_kind
      calls.each { |n| @edits[n] = -> { "#{helper_name(n.name)}(#{[n.receiver, *arguments(n)].map { text(_1) }.join(", ")})" } }
      passed.each { |n| @edits[n] = -> { "#{helper_name(n.name, "passed")}(#{text(n.receiver)}, #{text(n.block.expression)})" } }
      prepend_definitions { (names.map { helper_text(_1) } + passed.map(&:name).uniq.map { passed_text(_1) } + [holder_text(names)]).join("; ") + ";" }
    end

    def loose_each?
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.name == :each && n.block.is_a?(Prism::BlockNode) && (ps = n.block.parameters)

        !ps.is_a?(Prism::NumberedParametersNode) && !ps.is_a?(Prism::ItParametersNode) && ps.parameters && !ps.parameters.compact_child_nodes.all?(Prism::RequiredParameterNode)
      end
    end

    # `x.is_a?(Enumerator)` は、代わりのクラスのオブジェクトでも真
    def asked_kind
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && %i[is_a? kind_of?].include?(n.name) && n.receiver && (a = arguments(n)[0]).is_a?(Prism::ConstantReadNode) && %i[Enumerator Enumerable].include?(a.name)
        # ErrorPass の関数は、Enumerator を渡されたかを調べる
        next if n.safe_navigation? || (d = enclosing(n, Prism::DefNode)&.name.to_s).start_with?(PREFIX) && !d.start_with?("#{PREFIX}error_")

        t = temp
        @edits[n] = -> { "((#{t} = #{text(n.receiver)}).is_a?(#{KLASS}) || #{t}.is_a?(#{a.name}))" }
      end
    end

    # 書き換える前の、コメントを除いた文面
    def original = @original ||= Pass.instance_method(:code).bind_call(Pass.new(@counter.original.b, Prism.parse(@counter.original).value, @counter))

    def stored?(n) = named?(n) && n.block.nil?

    # `a.sort_by(&b)` の b が、nil かもしれない変数
    def passed?(n)
      return false unless named?(n) && n.arguments.nil? && n.block.is_a?(Prism::BlockArgumentNode) && (!(OWN + %i[each_pair each_key each_value]).include?(n.name) || n.block.expression.is_a?(Prism::NilNode))

      e = n.block.expression
      e = arguments(e)[0] if e.is_a?(Prism::CallNode) && e.name == :"#{PREFIX}block_check"
      e.is_a?(Prism::LocalVariableReadNode) && !given?(e) || e.is_a?(Prism::InstanceVariableReadNode) || e.is_a?(Prism::NilNode)
    end

    # いつも Proc が入る変数か（どの呼び出しもブロックを渡す def の `&b` か、Proc を作る式だけを入れる変数）
    def given?(e, seen = [])
      return false if seen.include?(e.name)
      return true if tested?(e)

      sets = sets_of(e)
      return sets.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && proc_value?(w.value, [*seen, e.name]) } unless sets.any? { |n| n.is_a?(Prism::BlockParameterNode) }

      d = enclosing(e, Prism::DefNode)
      return false unless sets.one? && d&.parameters&.block.equal?(sets[0]) && @nodes.grep(Prism::SymbolNode).none? { |n| n.unescaped == d.name.to_s }

      @nodes.grep(Prism::CallNode).none? { |n| n.name == d.name && (n.block.nil? || n.block.is_a?(Prism::BlockArgumentNode) && !proc_value?(n.block.expression, [*seen, e.name])) }
    end

    # `if b then a.map(&b) end`・`b ? a.map(&b) : 0` の中
    def tested?(e)
      up = e
      while (n = up) && (up = @parent[up])
        return true if up.is_a?(Prism::IfNode) && up.statements.equal?(n) && up.predicate.is_a?(Prism::LocalVariableReadNode) && up.predicate.name == e.name
      end
      false
    end

    def proc_value?(e, seen) = (e.is_a?(Prism::LocalVariableReadNode) && given?(e, seen)) || e.is_a?(Prism::LambdaNode) || e.is_a?(Prism::SymbolNode) || (e.is_a?(Prism::CallNode) && e.receiver.nil? && %i[proc lambda].include?(e.name) && e.block.is_a?(Prism::BlockNode))

    def named?(n)
      return false unless n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && n.receiver && !n.safe_navigation? && !heredocs_in?(n) && !n.receiver.is_a?(Prism::SelfNode)
      return false if arguments(n).size != (%i[each_slice each_cons].include?(n.name) ? 1 : 0) || arguments(n).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) || a.is_a?(Prism::KeywordHashNode) }
      # クラスやモジュール自身のメソッド
      return false if n.receiver.is_a?(Prism::ConstantReadNode) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == n.receiver.name }
      return false if original.match?(/\bdef\s+\w+\.#{Regexp.escape(n.name)}(?!\w)/n)
      return false if WALKS.include?(n.name) && (builtin_literal?(n.receiver) || walked?(n.receiver) || (sliced?(n.name) && @parent[n].is_a?(Prism::CallNode) && @parent[n].name == :first) || (n.receiver.is_a?(Prism::CallNode) && %i[step %].include?(n.receiver.name)) || !other_enumerable? || !defs_of(n.name).empty? || other_definition?(n.name))

      # 配列と Range のものは意味論が読む
      return false if HASH_ONLY.include?(n.name) && (!hashes? || array?(n.receiver))

      !enclosing(n, Prism::DefNode)&.name.to_s.start_with?("#{PREFIX}blockless_")
    end

    # 意味論が each_slice などを読む、配列か整数の Range と決まっている式か
    def walked?(e)
      return true if e.is_a?(Prism::CallNode) && %i[to_a sort sort_by map select].include?(e.name) && e.receiver && (e.name == :to_a || e.block)

      array?(e) { |v| builtin_literal?(v) }
    end

    # 配列のリテラルか、それだけを入れる変数か
    def array?(e, &also)
      return true if e.is_a?(Prism::ArrayNode) || also&.call(e)
      return false unless e.is_a?(Prism::LocalVariableReadNode)

      sets = sets_of(e)
      sets.any? && sets.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && (w.value.is_a?(Prism::ArrayNode) || also&.call(w.value)) }
    end

    # ローカル変数 e に値を入れるかもしれないノード。変数は def ごとに別のもの
    def sets_of(e)
      @named ||= @nodes.select { |n| !n.is_a?(Prism::LocalVariableReadNode) && !n.is_a?(Prism::CallNode) && n.respond_to?(:name) }.group_by(&:name)
      d = enclosing(e, Prism::DefNode)
      @named.fetch(e.name, []).select { |n| enclosing(n, Prism::DefNode).equal?(d) }
    end

    # Hash を作りうるファイルか
    def hashes? = @nodes.grep(Prism::HashNode).any? || original.match?(/\b(?:Hash|to_h|group_by|tally|JSON|Marshal|ENV)\b/n)

    # 配列・Hash・整数の Range のほかに、Enumerable のオブジェクトがありうるか
    def other_enumerable? = original.match?(/\binclude\b[^\n]*\bEnumerable\b|\bStruct\b|"\s*\.\.|\.\.\.?\s*"/n)

    # `loop { e.next }` の値は、StopIteration の result になる。代わりのクラスの例外は result を持たない
    def loop_value?
      code.match?(/\bresult\b/n) || @nodes.grep(Prism::CallNode).any? { |n| n.name == :loop && n.receiver.nil? && !discarded_loop?(n) }
    end

    def discarded_loop?(n)
      up = @parent[n]
      up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode))
    end

    def helper_name(m, kind = "stored") = "#{PREFIX}#{kind}_#{m.to_s.sub("!", "_bang")}"

    def passed_text(m) = "def #{helper_name(m, "passed")}(r, b) = b.nil? ? #{helper_name(m)}(r) : r.#{m}(&b)"

    def helper_text(m)
      return "def #{helper_name(m)}(r) = r.is_a?(Array) || (r.is_a?(Range) && r.begin.is_a?(Integer)) ? #{KLASS}.new(r, '#{m}', nil) : r.#{m}" if m == :bsearch

      kinds = { "Array" => ARRAY, "Hash" => HASH, "Range" => RANGE }.select { |_, ms| ms.include?(m) }.keys.map { "r.is_a?(#{_1})" }
      if WALKS.include?(m)
        kinds = ["r.is_a?(Enumerable) && !r.is_a?(Array) && !r.is_a?(Hash) && !r.is_a?(Enumerator) && !(r.is_a?(Range) && r.begin.is_a?(Integer))#{" && n.is_a?(Integer) && n > 0 && n < 1_048_576" if sliced?(m)}"]
        return "def #{helper_name(m)}(r, n) = (#{kinds[0]}) ? #{KLASS}.new(r, '#{m}', n) : r.#{m}(n)" if sliced?(m)
      end
      "def #{helper_name(m)}(r) = (#{kinds.join(" || ")}) ? #{KLASS}.new(r, '#{m}', nil) : r.#{m}"
    end

    def sliced?(m) = %i[each_slice each_cons].include?(m)

    def asked = @asked ||= @nodes.filter_map { |n| n.is_a?(Prism::CallNode) && n.receiver ? n.name : n.is_a?(Prism::SymbolNode) && n.unescaped.valid_encoding? && !n.unescaped.empty? ? n.unescaped.to_sym : nil }.uniq

    # `xs.map(&b)`・`xs.map(&:to_s)` のように `&` で渡す名前。クラスが同じ名前のメソッドを定義していると、意味論は配列などのメソッドに Proc を渡せない
    def handed
      @handed ||= @nodes.grep(Prism::CallNode).filter_map { |n| n.name if n.receiver && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression }.uniq
    end

    def holder_text(names)
      kept = METHODS.keys & asked
      # 重ねて呼ぶもの
      kept |= [:to_a]
      kept |= NEEDS.values_at(*(kept & NEEDS.keys)).flatten
      kept |= NEEDS.values_at(*(kept & NEEDS.keys)).flatten
      kept -= EXTERNAL + [:rewind] if @stops
      kept -= handed
      rest = (Enumerator.instance_methods - Object.instance_methods) & asked
      stubs = (rest - kept - handed - %i[each inspect lazy]).select { |m| m.match?(/\A[a-z_]\w*[?!]?\z/) }.map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"Enumerator##{m} of a stored method\")" }
      # 代わりのクラスの with_index・each_with_index から作るもの
      made = kept & %i[with_index each_with_index]
      two = pairs(names, made)
      live = mutates?
      steady = "!%w[#{UNSTEADY.join(" ")}].include?(name)"
      methods = METHODS.slice(*kept)
      methods = methods.merge(LIVE.slice(*kept)).transform_values { |t| checked(t) }.merge(same: SAME) if live
      text = "class #{KLASS}; def initialize(from, name, n); @from = from; @name = name; @label = %w[with_index each_slice each_cons].include?(name) && n != :__sr_unset ? n.inspect : nil; @n = n == :__sr_unset ? 0 : n; @at = 0; @items = nil; under = from.is_a?(#{KLASS}); @changing = under ? from.changing__sr : %w[#{CHANGING.join(" ")}].include?(name); " \
        "@own = under ? from.own__sr : !(from.is_a?(Array) || from.is_a?(Hash) || from.is_a?(Range)); " \
        "#{"@steady = under ? from.steady__sr && #{steady} : from.is_a?(Range) || from.is_a?(Array) && #{steady}; @seen = nil; @done = false; " if live}" \
        "@searches = under ? from.searches__sr : %w[#{(UNSIZED + KEYED).join(" ")}].include?(name); @pairs = #{two}; end; " \
        "def changing__sr = @changing; def own__sr = @own; #{"def steady__sr = @steady; " if live}def searches__sr = @searches; " \
        "def inspect = \"#<Enumerator: \" + @from.inspect + \":\" + @name + (@label.nil? ? \"\" : \"(\" + @label + \")\") + \">\"; " \
        "#{"def each; return(self) unless block_given?; #{PREFIX}walk { |x| @pairs ? yield(x[0], x[1]) : yield(x) }; end; " unless handed.include?(:each)}" \
        "def #{PREFIX}walk; #{(names | made).map { |m| "return(#{walk(m)}) if @name == '#{m}'" }.join("; ")}; nil; end; " \
        "#{(methods.values + stubs).join("; ")}; end"
      # 値を2つ渡す yield があると、ast.rb は `&:name` などを読めない
      two == "false" ? text.gsub("@pairs ? yield(x[0], x[1]) : yield(x)", "yield(x)").gsub("@pairs || ", "") : text
    end

    # each のブロックに、Hash の select や each_with_index などのように、2つの値を渡すか
    def pairs(names, made)
      two = []
      two << "from.is_a?(Hash) && %w[#{(names & PAIRS).join(" ")}].include?(name)" if names.intersect?(PAIRS)
      two << "name == 'each_with_index'" if names.include?(:each_with_index) || made.include?(:each_with_index)
      two << "name == 'with_index'" if made.include?(:with_index)
      two.empty? ? "false" : two.join(" || ")
    end

    # 配列や Hash を書き換えるかもしれないファイルか
    def mutates?
      @nodes.any? do |n|
        n.is_a?(Prism::CallNode) && (MUTATORS.include?(n.name) || n.name.end_with?("!") && n.name != :!) || n.class.name.match?(/::Index\w*(?:Write|Target)Node/)
      end
    end

    # `to_a.m { |x| 値 }` を、値を求めた後に受け手を確かめる形にする
    def checked(text)
      text.sub(/(?<=[; ])to_a\.(\w+\??(?:\(n\))?) \{ \|x\| (.*) \}(?=;)/) { "xs = to_a; xs.#{$1} { |x| __sr_same(xs, (#{$2})) }" }
    end

    def walk(m)
      return "@from.with_index(@n) { |x, i| yield([x, i]) }" if m == :with_index
      return "@from.each_with_index { |x, i| yield([x, i]) }" if m == :each_with_index
      return "@from.#{m}(@n) { |x| yield(x) }" if sliced?(m)

      one = "@from.#{m} { |x| yield(x) }"
      PAIRS.include?(m) ? "@from.is_a?(Hash) ? @from.#{m} { |k, v| yield([k, v]) } : #{one}" : one
    end
  end
end
