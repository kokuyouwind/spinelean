# frozen_string_literal: true

module SourceRewrite
  # ふつうのクラスに書いた `to_ary`（docs/decisions/2026-12-24-implicit-conversions.md）。
  #
  # `[1] + w`・`a, b = w`・`puts w` は、w が配列でなければ中で to_ary を呼ぶ。意味論の組み込みはファイルのメソッドを呼ばないので、
  # メソッドの名前を __sr_to_ary に変え、呼ぶところを文面に書き出す。
  #
  #   [1].concat(w)  →  __sr_ary_concat_1([1], w)     # 配列なら、引数を順に変換してから concat
  #   a, b = w       →  a, b = __sr_ary_try(w)        # to_ary がないか nil なら w のまま
  #
  # 書き出せない操作（引数が2つ以上のブロック・sort など）があれば、ファイルを書き換えない。
  class ToAryPass < Pass
    include Prelude
    include CoreChildren

    NAME = "#{PREFIX}to_ary"
    ARY = "#{PREFIX}ary"
    # 配列に呼ぶと、引数を変換するもの。:need は変換できなければ TypeError、:try は w のまま、:frozen は変換の前に凍結を調べる
    ARGUMENTS = { :+ => :need, :- => :need, :| => :need, :& => :need, :<=> => :try, concat: nil, replace: :frozen, union: :need, difference: :need,
                  intersection: :need, intersect?: :need, product: :need, zip: :try }.freeze
    OPERATORS = %i[+ - | & <=> *].freeze
    # 配列の要素（入れ子の先も）を変換するもの
    ELEMENTS = %i[flatten join transpose].freeze
    # 中で to_ary を呼びうるが、書き出していないもの
    HIDDEN = %i[flatten! assoc rassoc to_h flat_map collect_concat sort sort! sort_by sort_by! max min minmax max_by min_by minmax_by try_convert to_set inject reduce
                transform_values! deconstruct].freeze
    REFLECTION = /\b(?:method_missing|respond_to_missing\?|respond_to\?|instance_methods?|public_methods?|method_defined\?|methods|define_method|undef|undef_method|remove_method|prepend|refine|
                       instance_eval|instance_exec|class_eval|module_eval|class_exec|eval|binding|Marshal|ObjectSpace|Ractor|extend|public_send|__send__)(?!\w)/xn
    # ブロックに、いつも引数を2つ以上渡すもの
    PAIRS = %i[each_with_index each_with_object each_pair each_index].freeze
    # ブロックに渡す値が、いつも配列のもの
    ARRAYS = %i[product zip].freeze
    # 値を2つずつ渡す Enumerator でなければ、ブロックに値を1つずつ渡すもの
    ONE = %i[each map collect flat_map each_value each_key transform_values transform_keys sum group_by each_entry reverse_each cycle filter_map
             index rindex find_index find detect count partition step].freeze
    # Hash の片方だけを渡すもの
    VALUES = %i[each_value each_key transform_values transform_keys].freeze
    # 配列にも、to_ary を持つ値にもならない呼び出し
    PLAIN = %i[inspect to_s to_sym to_i to_f size length count join class name nil? empty? include? equal? is_a? kind_of? instance_of? ! == != < > <= >= frozen? object_id hash
               to_a map select reject sort uniq reverse keys values lines chars bytes split format sprintf].freeze

    private

    def plan
      @defs = @nodes.grep(Prism::DefNode).select { |n| n.name == :to_ary }
      return if @defs.empty?

      # 前の段が足した `respond_to?(:__sr_…)` は、この段が名前を変えるメソッドを調べない
      @strings = strings_only?
      raise GiveUp if code.gsub(/\brespond_to\?\(:#{PREFIX}/n, "").match?(REFLECTION) || helpers_redefined? || first_statement.nil? || core_opened?
      raise GiveUp unless @defs.all? { |d| plain_owner?(d) }
      # `puts` と `join` は、String を継承したクラスの値の to_ary を呼ばない
      raise GiveUp if @defs.any? { |d| core_child?(owner_class(d), %i[String]) && !(@strings && owner_class(d).name == :String) }
      # join の要素は、to_ary より先に to_str を見る
      raise GiveUp if code.match?(/\bto_str\b/n) && @nodes.grep(Prism::CallNode).any? { |n| %i[join *].include?(n.name) }

      @used = {}
      @nodes.each { |n| visit(n) }
      prepend_definitions { helpers }
    rescue GiveUp
      @edits.clear
    end

    # `Array` などを開いたか。継承したクラスの値は `is_a?(Array)` で見分けるので読める
    def core_opened?
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| ((n.is_a?(Prism::ClassNode) && n.superclass.nil?) || n.is_a?(Prism::ModuleNode)) && CORE_NAMES.include?(n.name) && !(APART.include?(n.name) && untouched?(n)) && !(@strings && n.name == :String) }
    end

    # 値が配列への変換に関わらない組み込みのクラス
    APART = %i[Integer Float Symbol NilClass TrueClass FalseClass].freeze

    # 足した関数が使う名前を定義していないか
    def untouched?(n) = descendants(n).none? { |d| d.is_a?(Prism::DefNode) && (ARGUMENTS.key?(d.name) || ELEMENTS.include?(d.name) || %i[to_ary * % [] []= == ! nil? class inspect to_s is_a? respond_to? equal? raise < <= > >=].include?(d.name)) || d.is_a?(Prism::AliasMethodNode) || d.is_a?(Prism::CallNode) && d.receiver.nil? && %i[include prepend alias_method define_method].include?(d.name) }

    # String にも to_ary を定義していて、値を配列に変換しうる操作が `a, b = v` だけのファイルか。`puts` などは、文字列なら to_ary を呼ばない
    def strings_only?
      return false unless @defs.any? { |d| owner_class(d)&.name == :String }

      others = ARGUMENTS.keys + ELEMENTS + HIDDEN + %i[puts Array * % sum zip send warn]
      @nodes.none? do |n|
        case n
        when Prism::CallNode then others.include?(n.name) && !(n.name == :puts && literals?(n)) || n.name == :[]= && n.arguments&.arguments.to_a.size != 2 || n.receiver.is_a?(Prism::ConstantReadNode) && %i[Array Hash].include?(n.receiver.name)
        when Prism::RangeNode, Prism::SplatNode then n.is_a?(Prism::RangeNode) || !@parent[n].then { |up| up.is_a?(Prism::MultiWriteNode) || up.is_a?(Prism::MultiTargetNode) }
        when Prism::BlockParametersNode then (q = n.parameters) && !@parent[n].is_a?(Prism::LambdaNode) && (q.requireds.size + q.posts.size + q.optionals.size > 1 || q.rest || q.requireds.any?(Prism::MultiTargetNode))
        when Prism::NumberedParametersNode then n.maximum > 1
        else n.respond_to?(:binary_operator) && ARGUMENTS.key?(n.binary_operator) && !n.value.is_a?(Prism::IntegerNode)
        end
      end
    end

    def literals?(n) = (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::StringNode) || a.is_a?(Prism::InterpolatedStringNode) || a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::IntegerNode) }

    # to_ary を書いたクラス。途中で凍結する to_ary は、変換の前後で調べる順が変わる。`==` も書いたクラスは、配列との比較（`[1] == w` は `w == [1]`）が変わるので読まない
    def plain_owner?(d)
      c = owner_class(d)
      d.receiver.nil? && c && unconditional?(d) && !c.slice.match?(/\b(?:private|protected)\b/) && !d.slice.match?(/\bfreeze\b/) && @nodes.grep(Prism::DefNode).none? { |n| %i[== eql? hash <=> puts].include?(n.name) }
    end

    def visit(n)
      case n
      when Prism::DefNode then n.name == :to_ary && @edits[n] = -> { rename(n) }
      when Prism::SymbolNode
        s = n.unescaped.to_sym
        raise GiveUp if (s == :to_ary || ARGUMENTS.key?(s) || ELEMENTS.include?(s) || HIDDEN.include?(s) || s == :sum) && method_name?(n)
      when Prism::AliasMethodNode then raise GiveUp if n.slice.include?("to_ary")
      when Prism::CallNode then call(n)
      when Prism::MultiWriteNode then multi(n)
      when Prism::ForNode then raise GiveUp
      when Prism::MultiTargetNode then raise GiveUp unless @spread&.key?(n)
      when Prism::BlockNode, Prism::LambdaNode then block(n)
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode
        op = n.binary_operator
        assign(n, op) if (ARGUMENTS.key?(op) || op == :*) && !plain?(n.value)
      when Prism::CallOperatorWriteNode, Prism::IndexOperatorWriteNode, Prism::ConstantOperatorWriteNode, Prism::ClassVariableOperatorWriteNode
        raise GiveUp if ARGUMENTS.key?(n.binary_operator) && !plain?(n.value)
      when Prism::ConstantReadNode
        # `[Array, 1].first.new(w)` のように、クラスを値として渡す形
        raise GiveUp if n.name == :Array && @parent[n].is_a?(Prism::ArrayNode) && code.match?(/\.new\b/n)
      end
    end

    def assign(n, op)
      f = use(op, 1)
      spell(n) { "#{n.name} = #{f}(#{n.name}, #{text(n.value)})" }
    end

    # `send(:f)`・`&:f`・`alias f g` のように、メソッドの名前として使うか（`:+` のほかの値は、どこかで名前に使うかもしれないとみなす）
    def method_name?(n)
      up = @parent[n]
      return !up.is_a?(Prism::AssocNode) unless n.unescaped.match?(/\Ato_ary\z/)

      up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::AliasMethodNode) || (up.is_a?(Prism::ArgumentsNode) && !%i[p puts push << ==].include?(@parent[up].then { _1.is_a?(Prism::CallNode) ? _1.name : nil }))
    end

    def rename(n)
      at = n.name_loc
      "#{render(n.location.start_offset, at.start_offset, [])}#{NAME}#{render(at.end_offset, n.location.end_offset, n.compact_child_nodes)}".b
    end

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n)

      @edits[n] = body
    end

    # to_ary を持つ値にも、それを含む配列にもならないとわかる式
    def plain?(n)
      return n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::NilNode) || n.is_a?(Prism::SymbolNode) if @strings

      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && plain?(n.body.body.last)
      when Prism::ArrayNode then n.elements.all? { plain?(_1) }
      when Prism::CallNode then n.receiver && PLAIN.include?(n.name) && (!%i[to_a map select reject sort uniq reverse keys values].include?(n.name) || plain?(n.receiver))
      when Prism::RangeNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then true
      else false
      end
    end

    # 引数に変換が要らないとわかる式。配列の中の要素は、引数の変換では見ない
    def fixed?(n) = plain?(n) || n.is_a?(Prism::ArrayNode) || n.is_a?(Prism::HashNode)

    def call(n)
      as = n.arguments&.arguments || []
      return explicit(n) if n.name == :to_ary
      return output(n, as) if n.name == :puts || (n.name == :Array && n.receiver.nil?)
      return if n.receiver.nil?
      return index_write(n, as) if n.name == :[]=
      return create(n, as) if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Array
      raise GiveUp if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Hash && n.name == :[]
      return if plain?(n.receiver) && as.all? { fixed?(_1) }

      raise GiveUp if HIDDEN.include?(n.name) || (n.name == :sum && !as.empty?) || (n.name == :send && !(as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)))
      return elements(n, as) if ELEMENTS.include?(n.name) || (n.name == :* && !as[0].is_a?(Prism::IntegerNode))
      return format(n, as) if n.name == :%
      return if !ARGUMENTS.key?(n.name) || as.empty? || as.all? { fixed?(_1) }

      return converted(n, as) if ARRAYS.include?(n.name) && as.size == 1 && n.block.is_a?(Prism::BlockNode) && !n.safe_navigation? && simple?(as)
      raise GiveUp if n.block || n.safe_navigation? || !simple?(as)

      call_helper(n, n.name, as)
    end

    # `a.product(w) { |x, y| … }`・`a.zip(w) { |x, y| … }`。引数が1つなら、変換は受け手の次に動く
    def converted(n, as)
      raise GiveUp if method_names.include?(n.name) || @edits[as[0]]

      @edits[as[0]] = -> { "#{ARY}_#{ARGUMENTS.fetch(n.name)}(#{inner(as[0])})" }
    end

    def simple?(as) = as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

    def call_helper(n, op, as)
      f = use(op, as.size)
      spell(n) { "#{f}(#{[n.receiver, *as].map { text(_1) }.join(", ")})" }
    end

    # `x.to_ary`
    def explicit(n)
      raise GiveUp if n.safe_navigation? || n.block || n.receiver.nil? && n.arguments

      # このクラスに to_ary がなければ、例外の文面が変わる
      raise GiveUp if (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && @defs.none? { |d| owner_class(d).equal?(enclosing(n, Prism::ClassNode)) }
      return spell(n) { NAME } if n.receiver.nil?
      return spell(n) { "self.#{NAME}" } if n.receiver.is_a?(Prism::SelfNode) && n.arguments.nil?
      raise GiveUp if n.arguments

      @used[:to_ary] = true
      spell(n) { "#{ARY}_call(#{text(n.receiver)})" }
    end

    def output(n, as)
      return if @strings || as.all? { plain?(_1) }
      raise GiveUp if !simple?(as) || n.block || n.safe_navigation?

      @used[n.name] = true
      return spell(n) { "#{"#{text(n.receiver)}." if n.receiver}#{n.name}(#{as.map { |a| plain?(a) ? text(a) : "#{ARY}_#{n.name == :puts ? "deep" : "try"}(#{text(a)})" }.join(", ")})" } if n.name != :puts || silent?
      # `$stdout` を差し替えたファイルでは、puts の行き先を関数の中で決められない
      raise GiveUp unless n.receiver.nil? && !code.match?(/\$(?:stdout|>)/n)

      @used[:show] = true
      spell(n) { "#{ARY}_show([#{as.map { |a| text(a) }.join(", ")}])" }
    end

    # to_ary が、出力も例外もなしに配列を返すと文面からわかるか。そうでなければ、puts は1つ書くごとに次の to_ary を呼ぶ
    def silent?
      @defs.all? do |d|
        body = d.body.is_a?(Prism::StatementsNode) && d.body.body
        body && body.last.is_a?(Prism::ArrayNode) && descendants(d).none?(Prism::CallNode)
      end
    end

    def create(n, as)
      raise GiveUp if n.name == :[] && as.any?(Prism::SplatNode)
      return unless n.name == :new && as.size == 1 && !fixed?(as[0])
      raise GiveUp if n.block || !simple?(as)

      spell(n) { "Array.new(#{ARY}_try(#{text(as[0])}))" }
    end

    def elements(n, as)
      return if n.name == :* && fixed?(n.receiver) && plain?(n.receiver)
      raise GiveUp if n.block || n.safe_navigation? || !simple?(as) || as.size > 1

      call_helper(n, n.name, as)
    end

    def format(n, as)
      return if as.size != 1 || fixed?(as[0]) || n.receiver.is_a?(Prism::IntegerNode)

      call_helper(n, :%, as)
    end

    # `a[i, n] = w`・`a[1..2] = w`
    def index_write(n, as)
      v = as.last
      return if fixed?(v) || (as.size == 2 && (as[0].is_a?(Prism::IntegerNode) || plain?(as[0]) && !as[0].is_a?(Prism::RangeNode)))
      raise GiveUp if n.safe_navigation? || !simple?(as) || (as.size > 2 && @nodes.grep(Prism::DefNode).any? { |d| d.name == :to_int })

      call_helper(n, :[]=, as)
    end

    # `a, b = w`
    def multi(n)
      return nested(n) if [*n.lefts, *n.rights].any?(Prism::MultiTargetNode)

      # 右辺が式1つのときだけ、その値を変換する
      return if n.value.is_a?(Prism::ArrayNode) || plain?(n.value)
      raise GiveUp if n.value.is_a?(Prism::SplatNode) || @edits[n.value]

      v = n.value
      from = v.location.start_offset
      # 代入の値を使うときの値は、変換する前の右辺
      used = !(@parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::ProgramNode)))
      t = temp if used
      @edits[n] = -> { "#{"(#{t} = #{text(v)}; " if used}#{render(n.location.start_offset, from, n.compact_child_nodes - [v])}#{ARY}_try(#{used ? t : text(v)})#{"; #{t})" if used}".b }
    end

    # `(a, b), c = w`。入れ子の左辺も、入る値を変換する。左から順に入れるので、いったん全部を別の変数に受ける
    def nested(n)
      raise GiveUp if @edits[n.value] || n.value.is_a?(Prism::SplatNode) || heredocs_in?(n)

      targets = descendants(n).select { |t| t.is_a?(Prism::MultiTargetNode) && enclosing(t, Prism::MultiWriteNode).equal?(n) }
      raise GiveUp unless (targets + [n]).all? { |t| [*t.lefts, *t.rest, *t.rights].all? { |x| leaf?(x) || x.is_a?(Prism::MultiTargetNode) } }

      targets.each { |t| (@spread ||= {}.compare_by_identity)[t] = true }
      @edits[n] = lambda do
        all = temp
        v = n.value
        "(#{all} = #{v.is_a?(Prism::ArrayNode) && v.opening_loc.nil? ? "[#{text(v)}]" : "(#{text(v)})"}; #{parts(n, all)}; #{all})"
      end
    end

    def leaf?(x) = x.is_a?(Prism::LocalVariableTargetNode) || x.is_a?(Prism::SplatNode) && x.expression.is_a?(Prism::LocalVariableTargetNode)

    # 値 from を m の左辺に分ける文
    def parts(m, from)
      later = []
      heads = [*m.lefts, *m.rest, *m.rights].map do |x|
        t = temp
        next "*#{t}".tap { later << "#{x.expression.name} = #{t}" } if x.is_a?(Prism::SplatNode)

        later << (x.is_a?(Prism::MultiTargetNode) ? parts(x, t) : "#{x.name} = #{t}")
        t
      end
      "#{heads.join(", ")}#{"," if heads.size == 1} = #{ARY}_try(#{from}); #{later.join("; ")}"
    end

    # 引数を分けうるブロック。`xs.each { |a, b| … }` を `xs.each { |t; a, b| a, b = __sr_ary_try(t); … }` に
    def block(n)
      ps = n.parameters
      return if ps.nil? || n.is_a?(Prism::LambdaNode)
      raise GiveUp if ps.is_a?(Prism::NumberedParametersNode) && ps.maximum > 1

      q = ps.parameters if ps.is_a?(Prism::BlockParametersNode)
      return if q.nil?

      all = (q.requireds + q.posts + [q.rest] + q.optionals).compact
      return unless all.size > 1 || all.any?(Prism::MultiTargetNode) || q.rest.is_a?(Prism::ImplicitRestNode)
      # 必須の引数がなく、既定値のある引数も1つだけの `|a = 1, *r|` は、配列を分けない
      return if q.requireds.empty? && q.posts.empty? && q.optionals.size < 2

      c = @parent[n]
      # 自作の with_index などもあれば、値を2つずつ渡す Enumerator か決まらない
      raise GiveUp if c.is_a?(Prism::CallNode) && paired_enumerator?(c.receiver) && method_names.include?(c.receiver.name)

      # 値をいつも2つ以上渡すか、要素が文面でわかる配列なら、そのまま分かれる
      split = all.size > 1 && !(c.is_a?(Prism::CallNode) && c.receiver && (PAIRS.include?(c.name) || ARRAYS.include?(c.name) && !method_names.include?(c.name) || hash_default?(c) || pairs?(c.receiver) && !VALUES.include?(c.name)))
      return if !split && all.none?(Prism::MultiTargetNode)

      raise GiveUp unless !split || c.is_a?(Prism::CallNode) && c.receiver && ONE.include?(c.name) && !method_names.include?(c.name) && !method_names.include?(:each)
      raise GiveUp if split && (paired_values? || several_values?(/\b(?:to_enum|enum_for|Enumerator)\b/n))
      return bind(n, ps, q) if split && all.size != q.requireds.size

      raise GiveUp if all.size != q.requireds.size || ps.locals.any?

      spread(n, ps, q.requireds, split)
    end

    # 値を2つずつ渡す Enumerator が、変数などに入るか。受け手になりうるので、値を1つずつ渡すと言えない
    def paired_values?
      return @paired_values[0] if @paired_values

      @paired_values = [@nodes.grep(Prism::CallNode).any? { |n| paired_enumerator?(n) && !((up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n)) }]
      @paired_values[0]
    end

    # `|a, b = 1, *r, z|`。CRuby は、既定値を計算する前に、書いた値を全部入れる
    def bind(n, ps, q)
      first, last = q.requireds, q.posts
      opts = q.optionals
      rest = q.rest.name if q.rest.is_a?(Prism::RestParameterNode)
      raise GiveUp unless q.keywords.empty? && q.keyword_rest.nil? && q.block.nil? && (first + last).all?(Prism::RequiredParameterNode)
      raise GiveUp if heredocs_in?(ps) || ps.locals.any?

      t, v, k = temp, temp, temp
      need = first.size + last.size
      steps = ["#{v} = #{ARY}_one(#{t}) + []", "#{k} = #{v}.size - #{need}"]
      steps << "#{k} = 0 if #{k} < 0" << "#{k} = #{opts.size} if #{k} > #{opts.size}"
      first.each_with_index { |x, i| steps << "#{x.name} = #{v}[#{i}]" }
      extra = temp if q.rest
      steps << "#{extra} = #{v}.size > #{need + opts.size} ? #{v}.size - #{need + opts.size} : 0" if extra
      last.each_with_index { |x, i| steps << "#{x.name} = #{v}[#{first.size + i} + #{k}#{" + #{extra}" if extra}]" }
      steps << "#{rest} = #{extra} > 0 ? #{v}[#{first.size} + #{k}, #{extra}] : []" if rest
      # 値がある引数を先に入れてから、残りの既定値を左から順に計算する
      opts.each_with_index { |x, i| steps << "#{x.name} = #{k} > #{i} ? #{v}[#{first.size + i}] : nil" }
      names = (first + opts + last).map(&:name) + [*rest, v, k, *extra]
      @edits[ps] = lambda do
        all = steps + opts.each_with_index.map { |x, i| "#{x.name} = (#{text(x.value)}) if #{k} <= #{i}" }
        "|#{t}; #{names.uniq.join(", ")}| #{all.join("; ")};#{" nil" if n.body.nil?}#{blank_lines(ps)}"
      end
    end

    def spread(n, ps, params, split)
      names = []
      steps = []
      heads = params.map do |r|
        next r.name.to_s.tap { |v| names << v if split } if r.is_a?(Prism::RequiredParameterNode)

        parts = r.lefts + [r.rest].compact + r.rights
        raise GiveUp unless parts.all? { |x| x.is_a?(Prism::RequiredParameterNode) || x.is_a?(Prism::SplatNode) && x.expression.is_a?(Prism::RequiredParameterNode) }

        (@spread ||= {}.compare_by_identity)[r] = true
        names.concat(parts.map { |x| (x.is_a?(Prism::SplatNode) ? x.expression : x).name.to_s })
        t = temp
        names << t if split
        steps << "#{parts.map(&:slice).join(", ")}#{"," if parts.size == 1 && parts[0].is_a?(Prism::RequiredParameterNode)} = #{ARY}_try(#{t})"
        t
      end
      if split
        t = temp
        steps.unshift("#{heads.join(", ")} = #{ARY}_try(#{t})")
        heads = [t]
      end
      @edits[ps] = -> { "|#{heads.join(", ")}; #{names.uniq.join(", ")}| #{steps.join("; ")};#{" nil" if n.body.nil?}#{blank_lines(ps)}" }
    end

    def blank_lines(n) = "\n" * n.slice.b.count("\n")

    # `Hash.new { |h, k| … }` のブロックは、いつも引数を2つ受け取る
    def hash_default?(c) = c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Hash

    # 要素が文面でわかるもの
    def pairs?(r)
      (r.is_a?(Prism::HashNode)) || (r.is_a?(Prism::ArrayNode) && r.elements.all?(Prism::ArrayNode)) || paired_enumerator?(r)
    end

    # --- 文面 ---

    def use(op, argc)
      @used[[op, argc]] = true
      "#{ARY}_#{{ :+ => "plus", :- => "minus", :| => "or", :& => "and", :<=> => "cmp", :* => "times", :% => "format", :[]= => "set" }.fetch(op, op.to_s.delete("?"))}_#{argc}"
    end

    def helpers
      out = ["def #{ARY}_try(x); return x if x.is_a?(Array) || !x.respond_to?(:#{NAME}); a = x.#{NAME}; return x if a.nil?; " \
             "raise TypeError, \"can't convert \#{x.class} to Array (\#{x.class}#to_ary gives \#{a.class})\" unless a.is_a?(Array); a; end",
             "def #{ARY}_need(x); return x if x.is_a?(Array); raise TypeError, \"no implicit conversion of \#{x.nil? || true == x || false == x ? x.inspect : x.class} into Array\" unless x.respond_to?(:#{NAME}); a = x.#{NAME}; " \
             "raise TypeError, \"can't convert \#{x.class} to Array (\#{x.class}#to_ary gives \#{a.class})\" unless a.is_a?(Array); a; end",
             "def #{ARY}_deep(x); a = #{ARY}_try(x); a.is_a?(Array) ? a.map { |e| #{ARY}_deep(e) } : a; end",
             "def #{ARY}_level(r, n) = n == 0 ? r : r.map { |e| a = #{ARY}_try(e); a.is_a?(Array) ? #{ARY}_level(a, n - 1) : a }",
             "def #{ARY}_one(x); a = #{ARY}_try(x); a.is_a?(Array) ? a : [a]; end"]
      out << "$#{ARY}_shown = []; def #{ARY}_shown(x); return puts(\"[...]\") if $#{ARY}_shown.any? { |v| v.equal?(x) }; a = #{ARY}_try(x); return puts(a) unless a.is_a?(Array); begin; $#{ARY}_shown.push(x); a.each { |e| #{ARY}_shown(e) }; ensure; $#{ARY}_shown.pop; end; nil; end; def #{ARY}_show(xs); xs.each { |x| #{ARY}_shown(x) }; nil; end" if @used[:show]
      out << "def #{ARY}_call(x) = x.respond_to?(:#{NAME}) ? x.#{NAME} : x.to_ary" if @used[:to_ary]
      use(:join, 1) if @used.key?([:*, 1])
      @used.each_key { |k| out << helper(*k) if k.is_a?(Array) }
      out << "def #{ARY}_long(x) = x.is_a?(Integer) && -9_223_372_036_854_775_808 <= x && x <= 9_223_372_036_854_775_807 || x.is_a?(Float) && -1e18 < x && x < 1e18" if @used.key?([:[]=, 3])
      out.map { "#{_1}; " }.join
    end

    def helper(op, argc)
      as = Array.new(argc) { "x#{_1}" }
      name = "def #{use(op, argc)}(r#{as.map { ", #{_1}" }.join})"
      plain = call_text(op, "r", as)
      case op
      when :[]=
        last = as.last
        # 位置と長さは、値より先に整数にする。整数にならなければ、値を変換する前に例外になる
        body = call_text(op, "r", [*as[0..-2], "#{ARY}_one(#{last})"])
        test = argc == 2 ? "r.is_a?(Array) && x0.is_a?(Range)" : "r.is_a?(Array) && #{as[0..-2].map { "#{ARY}_long(#{_1})" }.join(" && ")}"
        "#{name}; if #{test} && !r.frozen?; #{body}; else; #{plain}; end; #{last}; end"
      when :% then "#{name} = r.is_a?(String) ? r % #{ARY}_try(x0) : r % x0"
      when :* then "#{name} = r.is_a?(Array) && x0.is_a?(String) ? #{use(:join, 1)}(r, x0) : r * x0"
      when :flatten
        body = argc.zero? ? "#{ARY}_deep(r).flatten" : "#{ARY}_level(r, x0).flatten(x0)"
        "#{name} = r.is_a?(Array) ? #{body} : #{plain}"
      when :join
        # 入れ子の配列は、同じ区切りで join した文字列にする
        rest = as.map { ", #{_1}" }.join
        "#{name} = r.is_a?(Array) ? #{call_text(op, "r.map { |e| a = #{ARY}_try(e); a.is_a?(Array) ? #{use(op, argc)}(a#{rest}) : \"\#{a}\" }", as)} : #{plain}"
      when :transpose then "#{name} = r.is_a?(Array) ? r.map { |e| #{ARY}_need(e) }.transpose : r.transpose"
      when :concat
        # 2つ以上なら、1つ変換するたびに中身を写す
        # 凍結した配列は、変換の前に FrozenError
        return "#{name} = r.is_a?(Array) ? r.concat(r.frozen? ? [0] : #{ARY}_need(x0)) : #{plain}" if argc == 1

        "#{name}; return #{plain} unless r.is_a?(Array); return r.concat([0]) if r.frozen?; t = []; #{as.map { "t.concat(#{ARY}_need(#{_1}))" }.join("; ")}; r.concat(t); end"
      else
        kind = ARGUMENTS.fetch(op)
        test = "r.is_a?(Array)#{" && !r.frozen?" if kind == :frozen}"
        "#{name} = #{test} ? #{call_text(op, "r", as.map { "#{ARY}_#{kind == :try ? "try" : "need"}(#{_1})" })} : #{plain}"
      end
    end

    def call_text(op, r, as)
      return "#{r}[#{as[0..-2].join(", ")}] = #{as.last}" if op == :[]=

      OPERATORS.include?(op) ? "#{r} #{op} #{as[0]}" : "#{r}.#{op}#{"(#{as.join(", ")})" unless as.empty?}"
    end
  end
end
