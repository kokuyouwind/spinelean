# frozen_string_literal: true

require_relative "source_rewrite_enum_each"
require_relative "source_rewrite_method_table"

module SourceRewrite
  # Enumerable のクラスの each が、引数をとるか、ブロックに渡す値の数を決めないとき、使っている Enumerable のメソッドを
  # そのクラスに書く（docs/decisions/2026-12-29-block-shapes.md）。
  #
  #   class C                          class C
  #     include Enumerable               def map(&b); s = []; q = proc { |*w| s << (w.size == 0 ? b.call : …) }; each(&q); s; end
  #     def each; yield 1; yield 2, 3; end    def each; yield 1; yield 2, 3; end
  #   end                              end
  #
  # CRuby の Enumerable は、each が渡した値の並びを、そのままブロックに渡すメソッド（VALUES）と、2つ以上なら配列にまとめてから
  # 渡すメソッド（PACKED）を持つ。どちらも、each の途中でブロックを呼ぶ順を変えない。
  class EnumMethodPass < Pass
    include MethodTable

    # 名前 => [引数の書き方, はじめ, each の1回ごと, 終わり]。V は渡した値の並びでブロックを呼ぶ式、X はまとめた値、
    # B はまとめた値でブロックを呼ぶ式（値が0個なら、CRuby は0個のまま渡す）、BX は0個でも nil を渡すもの
    BLOCKS = {
      map: ["", "s = []; ", "s << V", "s"],
      flat_map: ["", "s = []; ", "t = V; t.is_a?(Array) ? s.concat(t) : s << t", "s"],
      filter_map: ["", "s = []; ", "t = V; s << t if t", "s"],
      count: ["", "n = 0; ", "n += 1 if V", "n"],
      find_index: ["", "n = -1; ", "n += 1; return n if V", "nil"],
      all?: ["", "", "return false unless V", "true"],
      any?: ["", "", "return true if V", "false"],
      none?: ["", "", "return false if V", "true"],
      take_while: ["", "s = []; ", "return s unless V; s << X", "s"],
      select: ["", "s = []; ", "x = X; s << x if B", "s"],
      reject: ["", "s = []; ", "x = X; s << x unless B", "s"],
      partition: ["", "s = []; t = []; ", "x = X; (B ? s : t) << x", "[s, t]"],
      group_by: ["", "h = {}; ", "x = X; (h[B] ||= []) << x", "h"],
      find: ["", "", "x = X; return x if B", "nil"],
      drop_while: ["", "s = []; n = true; ", "x = X; n = false if n && !B; s << x unless n", "s"],
      sort_by: ["", "s = []; ", "x = X; s << [B, x]", "s.sort_by { |e| e[0] }.map { |e| e[1] }"],
      sum: ["", "s = []; ", "x = X; s << BX", "s.sum"],
      each_entry: ["", "", "x = X; B", "self"],
      each_with_index: ["", "n = -1; ", "x = X; n += 1; B2(n)", "self"],
      each_with_object: ["m", "", "x = X; B2(m)", "m"],
    }.freeze
    PLAIN = {
      to_a: ["", "s = []; ", "s << X", "s"],
      count: ["", "n = 0; ", "n += 1", "n"],
      include?: ["o", "", "return true if X == o", "false"],
      first: ["", "", "return X", "nil"],
      take: ["n", "return [] if n == 0; return #{PREFIX}out_of_model(\"take of a number that is not a positive Integer\") unless n.is_a?(Integer) && n > 0; s = []; ", "s << X; return s if s.size == n", "s"],
      sort: ["", "", nil, "to_a.sort"],
      reverse_each: nil,
    }.compact.freeze
    SAME = { collect: :map, collect_concat: :flat_map, entries: :to_a, filter: :select, find_all: :select, detect: :find, member?: :include? }.freeze
    # 値を渡し終わってから使っても、ほかの動きとの順が変わらない each のときだけ、`to_a` の値に頼むもの
    QUIET = %i[min max sum tally minmax uniq zip each_slice each_cons drop each_with_index select map filter_map group_by partition reverse_each to_h inject reduce to_set first].freeze
    # ブロックのない `x.each_with_index` などを、すぐに使い切るもの
    ENDS = %i[map to_a select reject first flat_map to_h inject sum count].freeze

    NAMES = (Enumerable.instance_methods - Object.instance_methods).freeze
    HIDDEN = /\b(?:respond_to\?|public_send|send|__send__|alias|alias_method|undef|undef_method|remove_method|prepend|refine|extend|Lazy|lazy|to_enum|enum_for|instance_eval|instance_exec|class_eval|Array\(|Set|to_set)(?!\w)/n
    # 足す文が、配列・Hash・Proc などに対して呼ぶもの
    CALLED = %i[<< [] []= concat size proc call drop take map sort_by sum sort each to_a is_a? nil? == + < catch throw raise].freeze
    # 渡しただけで each を呼ぶ、組み込みのメソッド
    TAKERS = %i[zip chain product].freeze

    private

    def plan
      return if shown? || code.match?(HIDDEN) || helpers_redefined? || core_defs?(CALLED)

      return if mixes.empty? || mixes.size != code.scan(/\bEnumerable\b/n).size

      places = places()
      homes = places.map(&:last)
      return unless homes.any? { |h| odd?(h) } && !later?
      return if @nodes.grep(Prism::CallNode).any? { |n| TAKERS.include?(n.name) && arguments(n).any? }
      return if @nodes.grep(Prism::YieldNode).any? { |y| answered?(y) }

      @used = @nodes.grep(Prism::CallNode).select { |n| NAMES.include?(n.name) && (n.receiver || homes.any? { |h| enclosing(n, Prism::ClassNode)&.name == h.name }) }.group_by(&:name)
      (@used[:to_a] ||= []) if @nodes.any?(Prism::SplatNode)
      return if @used.values.flatten.any? { |c| handed?(c) }

      # ブロックを `yield` で呼ぶ形で書くか、`&b` で受け取る形で書くか
      counts = homes.map { |h| count_of(each_of(h)) }
      @edits.clear
      hollow.each { |n| @edits[n] = -> { blank(n) } }
      places.zip(counts) { |(n, h), k| fill(n, h, counts.all? ? k : nil) }
    rescue GiveUp
      @edits.clear
    end

    # each の中の yield の値を使うか。CRuby の Enumerable は、メソッドごとに違う値を返す
    def answered?(y)
      d = enclosing(y, Prism::DefNode)
      return false unless d && WALKS.include?(d.name)

      n = y
      until (up = @parent[n]).equal?(d)
        case up
        when Prism::StatementsNode then return false unless up.body.last.equal?(n)
        when Prism::IfNode, Prism::UnlessNode, Prism::WhileNode, Prism::UntilNode then return true if up.predicate.equal?(n)
        when Prism::BlockNode
          c = @parent[up]
          return !(c.is_a?(Prism::CallNode) && WALKS.include?(c.name))
        when Prism::ElseNode, Prism::BeginNode, Prism::ParenthesesNode, Prism::WhenNode, Prism::CaseNode, Prism::EnsureNode, Prism::RescueNode then nil
        else return true
        end
        n = up
      end
      false
    end

    # 渡されたブロックの値を捨てるもの
    WALKS = %i[each each_with_index each_index each_pair each_key each_value each_char reverse_each times upto downto step loop].freeze

    # ブロックでなく値を `&f` で渡すか。lambda や Symbol には、CRuby は違う数の値を渡しうる
    def handed?(c)
      return false unless c.block.is_a?(Prism::BlockArgumentNode)

      x = c.block.expression
      return VALUES.include?(SAME.fetch(c.name, c.name)) if x.is_a?(Prism::SymbolNode)

      !(x.is_a?(Prism::CallNode) && x.receiver.nil? && x.name == :proc && x.block.is_a?(Prism::BlockNode))
    end

    # 渡した値を、まとめずにブロックに渡すもの
    VALUES = %i[map flat_map filter_map count find_index all? any? none? one? take_while uniq to_h].freeze

    # 後の段が、ふつうの Enumerable のクラスに直せるか
    LATER = [EachParameterPass, EachBlockPass, EachValuesPass].freeze

    def later?
      text = @src.dup.force_encoding(@enc)
      LATER.each do |k|
        root = Prism.parse(text).value
        text = k.new(text, root, @counter.dup).run
      end
      after = self.class.new(text, Prism.parse(text).value, @counter.dup)
      !after.send(:still?)
    end

    def still? = places.any? { |_, h| odd?(h) }

    def mixes = @mixes ||= @nodes.grep(Prism::CallNode).select { |n| n.name == :include && arguments(n).any? { |a| a.slice.delete_prefix("::") == "Enumerable" } }

    # モジュールの本体の `include Enumerable`
    def hollow = mixes.select { |n| @parent[@parent[n]].is_a?(Prism::ModuleNode) }

    # Enumerable が入る文と、そのクラス。`module L; include Enumerable; end` は、L を include するクラスに入る
    def places
      names = hollow.map do |n|
        m = @parent[@parent[n]]
        raise GiveUp unless top?(m) && spaces[m.name]&.size == 1 && body_of(m).size == 1 && arguments(n).size == 1 && n.receiver.nil?

        m.name
      end
      uses = @nodes.grep(Prism::ConstantReadNode).select { |n| names.include?(n.name) && !(space?(@parent[n]) && @parent[n].constant_path.equal?(n)) }.map { |n| @parent[@parent[n]] }
      raise GiveUp unless uses.all? { |n| n.is_a?(Prism::CallNode) && n.name == :include && n.receiver.nil? }

      (mixes - hollow + uses.uniq).map { |n| [n, home(n)] }
    end

    # include の文 n のあるクラス
    def home(n)
      c = @parent[@parent[n]]
      raise GiveUp unless c.is_a?(Prism::ClassNode) && top?(c) && spaces[c.name]&.size == 1 && n.receiver.nil? && arguments(n).size == 1 && !heredocs_in?(n)
      raise GiveUp if body_of(c).any? { |s| s.is_a?(Prism::CallNode) && %i[private protected module_function].include?(s.name) && arguments(s).empty? && s.location.start_offset < n.location.start_offset }
      raise GiveUp unless each_of(c)

      # Enumerable をもう include している上のクラスや、組み込みのクラスを継承すると、メソッドの近さが変わる
      raise GiveUp if (ups(c.name) - hollow.map { |h| @parent[@parent[h]].name }).any? { |u| spaces[u] ? enumerable?(u) : u != :Enumerable && u != :Comparable && u != :Kernel && u != :Object }
      raise GiveUp if descendants(c).any? { |s| (s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode)) && NAMES.include?(enclosing(s, Prism::DefNode)&.name) }

      c
    end

    def enumerable?(u) = spaces[u].any? { |c| body_of(c).any? { |s| s.is_a?(Prism::CallNode) && s.name == :include && arguments(s).any? { |a| a.slice.delete_prefix("::") == "Enumerable" } } }

    def each_of(c) = body_of(c).grep(Prism::DefNode).select { |d| d.name == :each && d.receiver.nil? }.then { |ds| ds.size == 1 ? ds[0] : nil }

    # そのままでは読めない each か
    def odd?(c)
      d = each_of(c)
      !d.parameters.nil? || yields(d).any? { |y| arguments(y).size > 1 || arguments(y).any?(Prism::SplatNode) }
    end

    def yields(d) = d.body ? descendants(d.body).grep(Prism::YieldNode) : []

    # each がいつも同じ数だけ値を渡すなら、その数
    def count_of(d)
      return if d.parameters&.block

      sizes = yields(d).map { |y| arguments(y).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } ? nil : arguments(y).size }.uniq
      sizes[0] if sizes.size == 1 && sizes[0] && sizes[0] > 0
    end

    def fill(n, home, count)
      own = body_of(home).grep(Prism::DefNode).select { |d| d.receiver.nil? }.map(&:name) + later_names(home, n)
      raise GiveUp if body_of(home).any? { |s| s.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor attr_writer].include?(s.name) && (names_of(arguments(s)) || NAMES).intersect?(NAMES) }

      @quiet = quiet?(each_of(home))
      wanted = @used.keys - own
      wanted << :to_a if !own.include?(:to_a) && !wanted.include?(:to_a)
      raise GiveUp if own.include?(:to_a) && (wanted - [:to_a]).any? { |m| through_array?(m) }

      texts = wanted.map { |m| method_text(m, count) }
      d = each_of(home)
      take_block(d) unless count || d.parameters&.block
      @edits[n] = -> { "#{mixes.include?(n) ? "nil#{blank(n)}" : inner(n)}; #{texts.join("; ")}" }
    end

    # `yield` で呼ぶ each を、`&b` を受け取る形にする（`yield` は YieldCallPass が直す）
    def take_block(d)
      raise GiveUp if d.name_loc.nil? || heredocs_in?(d)

      if d.parameters
        ps = d.parameters
        @edits[ps] = -> { "#{inner(ps)}, &#{PREFIX}b" }
      else
        b = d.body or raise GiveUp
        at = d.rparen_loc&.end_offset || d.name_loc.end_offset
        @edits[d] = -> { "def each(&#{PREFIX}b)".b + render(at, d.location.end_offset, [b]) }
      end
    end

    # include Enumerable より後に include したモジュールのメソッドは、Enumerable のものより近い
    def later_names(home, n)
      mixes = body_of(home).select { |s| s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil? && s.location.start_offset > n.location.start_offset }
      mixes.flat_map { |s| arguments(s) }.flat_map do |a|
        raise GiveUp unless a.is_a?(Prism::ConstantReadNode) && spaces[a.name] && ups(a.name).empty?

        spaces[a.name].flat_map { body_of(_1) }.grep(Prism::DefNode).map(&:name)
      end
    end

    def through_array?(m)
      m = SAME.fetch(m, m)
      !(BLOCKS.key?(m) || PLAIN.key?(m)) || forms(m).any? { |f| form_of(m, f).nil? }
    end

    # 使い方の種類 [引数の数, ブロックの有無]
    def forms(name)
      names = [name, *SAME.select { |_, v| v == name }.keys]
      @forms ||= {}
      @forms[name] ||= names.flat_map { |m| @used[m] || [] }.map do |c|
        raise GiveUp if arguments(c).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

        [arguments(c).size, !c.block.nil?, c.block.nil? && ends?(c)]
      end.uniq
    end

    # ブロックなしの呼び出しの値を、そのまま ENDS のどれかで使い切るか
    def ends?(c)
      up = @parent[c]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && ENDS.include?(up.name) && !up.safe_navigation?
    end

    def form_of(name, (size, block, _))
      t = (block ? BLOCKS : PLAIN)[name]
      t = PLAIN[:take] if name == :first && size == 1 && !block
      t if t && (t[0].empty? ? 0 : 1) == size
    end

    # メソッド m の定義。使い方が2通り以上なら、引数とブロックの有無で分ける
    def method_text(m, count)
      name = SAME.fetch(m, m)
      uses = m == :to_a && forms(name).empty? ? [[0, false, false]] : forms(name)
      sizes = uses.map(&:first).uniq
      raise GiveUp if sizes.max > 1

      given = uses.any? { |u| u[1] }
      n = "k"
      cases = uses.map { |u| [u, form_text(name, u, count, n)] }
      params = [sizes == [0] ? nil : sizes == [1] ? n : "#{n} = :#{PREFIX}unset", given && count.nil? ? "&b" : nil].compact
      tests_of = count.nil? ? { true => "!b.nil?", false => "b.nil?" } : { true => "block_given?", false => "!block_given?" }
      body = cases.map do |(size, block, _), text|
        tests = [sizes.size > 1 ? "#{"!" if size == 1}(:#{PREFIX}unset == #{n})" : nil, given ? tests_of[block] : nil].compact
        tests.empty? ? text : "if #{tests.join(" && ")}; #{text}; end"
      end
      "def #{m}#{"(#{params.join(", ")})" unless params.empty?}; #{body.join("; ")}#{"; #{PREFIX}out_of_model(\"#{m} called in another way\")" if body.any? { |b| b.start_with?("if ") }}; end"
    end

    def form_text(name, use, count, n)
      size, block, ends = use
      form = form_of(name, use)
      if form.nil?
        raise GiveUp unless @quiet && QUIET.include?(name) && (block || size == 1 || ends || %i[min max sum tally minmax uniq].include?(name))
        raise GiveUp if block

        return "return to_a.#{name}#{"(#{n})" if size == 1}"
      end

      ps, first, step, last = form
      first = first.gsub(/\bn\b/, n) if size == 1 && %i[take first].include?(name)
      return "return #{last}" if step.nil?

      step = size == 1 && %i[take first].include?(name) ? step.gsub(/\bn\b/, n) : step
      step = step.gsub(/\b#{ps}\b/, n) if %w[o m].include?(ps)
      last = n if last == ps && ps == "m"
      "#{first}#{walk(step, count)}; return #{last}"
    end

    def walk(step, count)
      if count
        xs = (1..count).map { |i| "#{PREFIX}w#{i}" }
        x = count == 1 ? xs[0] : "[#{xs.join(", ")}]"
        text = step.gsub(/\bV\b/) { "yield(#{xs.join(", ")})" }.gsub(/\bB2\((\w+)\)/) { "yield(x, #{$1})" }.gsub(/\bBX?\b/) { "yield(x)" }.gsub(/\bX\b/) { x }
        "each { |#{xs.join(", ")}| #{text} }"
      else
        w, b = "w", "b"
        x = "(#{w}.size < 2 ? #{w}[0] : #{w})"
        text = step.gsub(/\bV\b/) { spread(b, w) }.gsub(/\bB2\((\w+)\)/) { "#{b}.call(x, #{$1})" }.gsub(/\bBX\b/) { "#{b}.call(x)" }.gsub(/\bB\b/) { "(#{w}.size == 0 ? #{b}.call : #{b}.call(x))" }.gsub(/\bX\b/) { x }
        "q = proc { |*#{w}| #{text} }; each(&q)"
      end
    end

    # 値の並び w を、ばらして b に渡す
    def spread(b, w)
      max = [@nodes.grep(Prism::YieldNode).map { |y| arguments(y).size }.max || 0, @nodes.grep(Prism::ArrayNode).map { |a| a.elements.size }.max || 0, 2].max.clamp(2, 6)
      arms = (0..max).map { |k| "#{w}.size == #{k} ? #{b}.call#{"(#{(0...k).map { |i| "#{w}[#{i}]" }.join(", ")})" if k > 0} : " }
      "(#{arms.join}#{PREFIX}out_of_model(\"each with many values\"))"
    end

    # each が、値を渡すほかに何もしないか
    def quiet?(d)
      return true if d.body.nil?

      descendants(d.body).all? do |n|
        case n
        when Prism::CallNode then %i[each call + - *].include?(n.name) && (n.name != :each || n.receiver.is_a?(Prism::InstanceVariableReadNode))
        when Prism::StatementsNode, Prism::YieldNode, Prism::ArgumentsNode, Prism::IntegerNode, Prism::SymbolNode, Prism::StringNode, Prism::ArrayNode, Prism::NilNode, Prism::SelfNode,
             Prism::InstanceVariableReadNode, Prism::LocalVariableReadNode, Prism::BlockArgumentNode, Prism::BlockNode, Prism::BlockParametersNode, Prism::ParametersNode,
             Prism::RequiredParameterNode, Prism::SplatNode then true
        end
      end
    end
  end
end
