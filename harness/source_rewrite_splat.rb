# frozen_string_literal: true

module SourceRewrite
  # `def f(a, *r)` を、残りの引数を1つの配列で受け取る `def f(a, r)` に、`f(1, 2, 3)` を `f(1, [2, 3])` にする。
  #
  # 意味論は、`*r` を持つメソッドにブロックを渡す呼び出し、`*r` の後ろの必須の引数、クラスのメソッドでないものへの `*xs` を読まない。
  # f という名前の def と、f を呼ぶ文面が全部書き換えられるときだけ、書き換える（KeywordPass と同じ調べ方）。
  class RestPass < KeywordPass
    # def の形: 前の必須の引数・必須でない引数・後ろの必須の引数の数と、`*r` があるか
    Shape = Struct.new(:front, :optionals, :posts, :rest) do
      def least = front + posts
      def most = least + optionals
    end

    private

    def plan
      return unless @nodes.of(Prism::RestParameterNode, Prism::ParametersNode).any? { |n| n.is_a?(Prism::RestParameterNode) || (n.is_a?(Prism::ParametersNode) && !n.posts.empty?) }
      return if splat_differs? || helpers_redefined? || code.match?(/\bruby2_keywords\b/n)
      # NoMethodError の args は、書いたままの引数
      return if code.match?(/\.args\b/n) && code.match?(/\b(?:NoMethodError|NameError)\b/n)

      @classes = @nodes.grep(Prism::ClassNode).group_by { _1.name }
      build_groups
      # トップレベルのメソッドは private なので、受け手のある呼び出しは組み込みのメソッドに届く
      @groups.each_value { |g| g.calls.reject! { |c| c.is_a?(Prism::CallNode) && c.receiver && !c.receiver.is_a?(Prism::SelfNode) } if BUILTIN[g.key] && !builtin_name?(g) }
      @groups.each_value do |g|
        next unless g.ok && target?(g) && needed?(g)

        begin
          shape = shape_of(g)
          # 書き換えられない形なら GiveUp になる（作った文面は捨てる）
          g.calls.each { |c| call_text(c, g, shape) }
        rescue GiveUp
          next
        end
        g.defs.each do |d, _|
          @counter.lists[[owner_class(d)&.name, d.name, d.parameters.rest.name]] = true if shape.rest
          @edits[d] = -> { def_text(d) }
        end
        g.calls.each { |c| @edits[c] = -> { call_text(c, g, shape) } }
      end
    end

    # 名前を値で渡す `send(m)` は、その名前がこのファイルの Symbol か String に書いてあるときだけ、ここの def に届く
    def dynamic?
      super && (code.match?(/\b(?:to_sym|intern|\w*methods|method_missing|respond_to_missing\?|instance_method|define_method|eval)(?!\w)|:"/n) || @nodes.any?(Prism::InterpolatedStringNode) || @nodes.grep(Prism::CallNode).any? { |n| %i[refine prepend new].include?(n.name) && n.block })
    end

    def reached_by_name?(name) = @nodes.grep(Prism::StringNode).any? { |n| !n.unescaped.empty? && name.to_s.start_with?(n.unescaped) }

    def target?(g) = g.defs.any? { |d, _| d.parameters && (d.parameters.rest.is_a?(Prism::RestParameterNode) || !d.parameters.posts.empty?) }

    # トップレベルにだけあり、クラスの中からは呼ばない名前なら、組み込みのクラスにあってもよい
    def builtin_name?(g)
      return false unless BUILTIN[g.key]

      code.match?(/\b(?:instance_eval|instance_exec|\w+_eval|\w+_exec|define_method|define_singleton_method)\b/n) || !(g.defs + g.calls.select { |c| !c.is_a?(Prism::CallNode) || c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) }.map { [_1] }).all? do |n, _|
        enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? && !(n.is_a?(Prism::DefNode) && n.receiver)
      end
    end

    # 意味論がそのまま読めない呼び出しか、後ろの必須の引数があるか
    def needed?(g)
      g.defs.any? { |d, _| !d.parameters.nil? && !d.parameters.posts.empty? } || g.calls.any? do |c|
        c.is_a?(Prism::ForwardingSuperNode) || (c.block || (c.arguments&.arguments || []).any?(Prism::SplatNode))
      end
    end

    # クラスやライブラリが、このファイルに書いていない引数で呼ぶもの
    OUTSIDE = %i[to_json inherited included extended prepended method_added const_missing].freeze

    # g の呼び出しか def に、ここに書いていない相手があるか
    def outside?(g)
      return true if OUTSIDE.include?(g.key)
      # `Data.define`・`Dir.each_child` のような、組み込みのクラス自身のメソッド
      return true if g.key.is_a?(Symbol) && @nodes.any? do |n|
        up = @parent[n]
        n.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name) && Object.const_defined?(n.name) && !(up.is_a?(Prism::ClassNode) && n.equal?(up.superclass)) &&
          !(up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.name != g.key) && Object.const_get(n.name).respond_to?(g.key)
      end
      # `open(path)` は、`def open` を実行するまで組み込みのメソッドに届く
      return true if g.key.is_a?(Symbol) && BUILTIN[g.key] && g.calls.any? { |c| c.location.start_offset < g.defs.map { |d, _| d.location.start_offset }.min }
      # トップレベルのメソッドは private。受け手のある呼び出しは NoMethodError で、その args は書いたままの引数
      return true if g.defs.all? { |d, _| d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? } && g.calls.any? { |c| c.is_a?(Prism::CallNode) && c.receiver && !c.receiver.is_a?(Prism::SelfNode) }

      g.calls.any? { |c| (c.is_a?(Prism::SuperNode) || c.is_a?(Prism::ForwardingSuperNode)) && g.key.is_a?(Symbol) && !parent_def?(owner_class(enclosing(c, Prism::DefNode)), g) }
    end

    # c の上に、g の def を持つクラスがあるか
    def parent_def?(c, g)
      return true if c.nil? || g.defs.any? { |d, _| owner_class(d).nil? }

      seen = [c.name]
      while c&.superclass.respond_to?(:name) && !seen.include?(c.superclass.name)
        seen << (up = c.superclass.name)
        return true if g.defs.any? { |d, _| owner_class(d).name == up }

        c = @classes[up]&.find(&:superclass)
      end
      false
    end

    def shape_of(g)
      raise GiveUp if outside?(g)
      raise GiveUp if g.key.is_a?(Symbol) && (builtin_name?(g) || (KeywordPass.instance_method(:dynamic?).bind_call(self) && reached_by_name?(g.key)))

      shapes = g.defs.map do |d, sig|
        p = d.parameters
        raise GiveUp if p.nil? || sig.keywords? || !unconditional?(d) || heredocs_in?(p) || p.keyword_rest || (p.rest && (!p.rest.is_a?(Prism::RestParameterNode) || p.rest.name.nil?))
        raise GiveUp unless (p.requireds + p.posts).all?(Prism::RequiredParameterNode)

        names = [*p.requireds, *p.optionals, p.rest, *p.posts, p.block].compact.filter_map(&:name)
        raise GiveUp if names.uniq.size != names.size || descendants(d).any? { |x| x.is_a?(Prism::CallNode) && %i[binding local_variables].include?(x.name) }
        raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::ForwardingSuperNode) && !super_target(x).equal?(g) }

        Shape.new(p.requireds.size, p.optionals.size, p.posts.size, !p.rest.nil?)
      end
      raise GiveUp if shapes.uniq.size != 1

      shapes[0]
    end

    def def_text(d)
      p = d.parameters
      list = [*p.requireds, *p.posts].map { text(_1) } + [p.rest&.name&.to_s].compact + [*p.optionals, p.block].compact.map { text(_1) }
      from, to = (d.lparen_loc || p.location).start_offset, (d.rparen_loc || p.location).end_offset
      gap = "\n" * @src.byteslice(from, to - from).count("\n")
      @src.byteslice(d.location.start_offset, from - d.location.start_offset).rstrip + "(#{list.join(", ")}#{gap})".b + render(to, d.location.end_offset, [d.body].compact)
    end

    def call_text(c, g, shape)
      # 引数をそのまま渡す super は、いまの引数の値を渡す
      if c.is_a?(Prism::ForwardingSuperNode)
        p = enclosing(c, Prism::DefNode).parameters
        raise GiveUp if c.block

        return zsuper_text(p, shape) if g.defs.none? { |d, _| d.parameters.equal?(p) }

        return "super(#{[*[*p.requireds, *p.posts].map { _1.name.to_s }, *("#{p.rest.name} + []" if p.rest), *p.optionals.map { _1.name.to_s }].join(", ")})"
      end
      raise GiveUp if builtin_target?(c) || (c.is_a?(Prism::CallNode) && c.attribute_write?) || heredocs_in?(c)

      as = arguments_of(c)
      return settled_call(c, as, shape) if settled?(as, shape)

      # どの引数に何が入るかが、`*xs` の要素の数で決まる
      setup, r = bind_receiver(c)
      raise GiveUp if c.is_a?(Prism::CallNode) && c.safe_navigation?

      t = temp
      expected = shape.rest ? "#{shape.least}+" : [shape.least, shape.most].uniq.join("..")
      refuse = sure_target?(c, g) && !miscounted?(c) ? "raise(ArgumentError, \"wrong number of arguments (given \#{#{t}.size}, expected #{expected})\")" : "#{PREFIX}out_of_model(\"*x of a wrong size\")"
      parts = (0..shape.optionals).map do |o|
        front, opts = Array.new(shape.front) { "#{t}[#{_1}]" }, Array.new(o) { "#{t}[#{shape.front + _1}]" }
        posts = Array.new(shape.posts) { "#{t}[#{t}.size - #{shape.posts - _1}]" }
        rest = o < shape.optionals ? "[]" : "#{t}.drop(#{shape.front + o})#{".take(#{t}.size - #{shape.least + o})" if shape.posts.positive?}"
        call = join_call(c, r, [*front, *posts, *(rest if shape.rest), *opts])
        o < shape.optionals || !shape.rest ? "#{t}.size == #{shape.least + o} ? #{call} : " : call
      end
      few = shape.least.positive? ? "#{t}.size < #{shape.least} ? #{refuse} : " : ""
      parts << refuse unless shape.rest
      out = "(#{setup}#{t} = #{splat_array_text(as)}; #{few}#{parts.join})"
      raise GiveUp if out.count("\n") > @src.byteslice(c.location.start_offset, c.location.length).count("\n") || out.bytesize > SplatPass::LIMIT

      out
    end

    # 引数の形が違う def の中の、引数を書かない super
    def zsuper_text(p, shape)
      raise GiveUp unless p.nil? || (p.requireds.grep_v(Prism::RequiredParameterNode) + p.optionals + p.posts + p.keywords + [p.rest, p.keyword_rest].compact).empty?

      tail = p.nil? ? [] : p.requireds.map { _1.name.to_s }
      raise GiveUp unless tail.size >= shape.least && (shape.rest || tail.size <= shape.most)

      front, posts = tail.shift(shape.front), tail.pop(shape.posts)
      opts = tail.shift(shape.optionals)
      "super(#{[*front, *posts, *("[#{tail.join(", ")}]" if shape.rest), *opts].join(", ")})"
    end

    # 引数より先に読む受け手を入れる文と、受け手の文面
    def bind_receiver(c)
      r = receiver_of(c)
      return ["", r] if r.nil? || r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode)

      v = temp
      ["#{v} = (#{text(r)}); ", v]
    end

    def receiver_of(c) = c.is_a?(Prism::CallNode) ? c.receiver : nil

    # 最後のキーワード引数は、Hash を1つ渡すのと同じ
    def arguments_of(c)
      pos, kh = call_args(c)
      raise GiveUp if pos.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) } || (c.block.is_a?(Prism::BlockArgumentNode) && c.block.expression.nil?)
      return pos if kh.nil?
      raise GiveUp if uncopied?(c) || kh.elements.any?(Prism::AssocSplatNode) || repeated_keys?(kh.elements)

      @edits[kh] ||= -> { "{#{pairs_text(kh.elements)}}" }
      [*pos, kh]
    end

    # `*xs` の要素の数によらず、どの引数がどこに入るかが決まるか
    def settled?(as, shape)
      i = as.index { _1.is_a?(Prism::SplatNode) }
      return (as.size >= shape.least && (shape.rest || as.size <= shape.most)) || raise(GiveUp) if i.nil?

      shape.rest && i >= shape.front + shape.optionals && as.reverse.index { _1.is_a?(Prism::SplatNode) } >= shape.posts
    end

    # 引数を、書き換えた def の順に並べた呼び出し。順が変わるときは、書いた順に変数に入れてから渡す
    def settled_call(c, as, shape)
      front, tail = as.first(shape.front), as.drop(shape.front)
      posts = tail.pop(shape.posts)
      opts = tail.shift(shape.optionals)
      moved = (!opts.empty? && (!tail.empty? || !posts.empty?)) || (!posts.empty? && !tail.empty?)
      pre = []
      recv = receiver_of(c)
      show = ->(a) { text(a) }
      if moved && !as.all? { |a| still_argument?(a) }
        raise GiveUp if as.any?(Prism::SplatNode) || (c.is_a?(Prism::CallNode) && c.safe_navigation?)

        setup, recv = bind_receiver(c)
        pre << setup.delete_suffix("; ") unless setup.empty?
        names = as.to_h { |a| [a, constant?(a) ? text(a) : temp] }.compare_by_identity
        as.each { |a| pre << "#{names[a]} = #{text(a)}" unless constant?(a) }
        show = ->(a) { names[a] }
      end
      rest = tail.any?(Prism::SplatNode) ? splat_array_text(tail) : "[#{tail.map(&show).join(", ")}]"
      call = join_call(c, recv, [*front.map(&show), *posts.map(&show), *(rest if shape.rest), *opts.map(&show)])
      pre.empty? ? call : "(#{pre.join("; ")}; #{call})"
    end
  end

  # 呼び出しの引数の `*xs`（docs/decisions/2026-12-23-splat-arguments.md）。
  #
  # 要素の数で場合分けした、ふつうの呼び出しにする。`f(a, *xs)` は、f の引数が3つまでなら
  # `(xs.size == 0 ? f(a) : xs.size == 1 ? f(a, xs[0]) : xs.size == 2 ? f(a, xs[0], xs[1]) : …)`。
  # 数が決まる `*[a, b]`・`*nil` はその場に並べる。数えた枝より多ければ、意味論の対象外の印を通る（呼ぶメソッドが1つに
  # 決まるときは、CRuby と同じ ArgumentError）。クラスのメソッドの `o.f(a, *xs)` は、意味論がそのまま読むので残す。
  class SplatPass < Pass
    # 引数の数に上限のないメソッドと、組み込みのメソッドの、数える引数の数
    MANY = 8
    FEW = 4
    WIDEST = 24
    # 組み込みのメソッドのうち、引数がいくつでもよいもの
    VARIADIC = %i[push append unshift prepend insert concat union difference intersection merge merge! update zip product values_at fetch_values
                  slice except dig format sprintf printf call yield () new delete count tr send __send__ public_send].freeze
    # harness/ast.rb が読む引数の数が決まっているメソッドの、下限と上限（クラスの new は受け手の名前で引く）
    LIMITS = { send: [1, MANY], __send__: [1, MANY], public_send: [1, MANY], format: [1, MANY], sprintf: [1, MANY], printf: [1, MANY], merge: [0, 4], merge!: [0, 4], update: [0, 4],
               permutation: [0, 1], raise: [0, 2] }.freeze
    NEW_LIMITS = { Hash: [0, 1], String: [0, 1], StringIO: [0, 1], Object: [0, 0], Set: [0, 1], Array: [0, 2], Regexp: [1, 2] }.freeze
    # 組み込みのクラスの new が受け取る引数の数（多すぎるときの message の書き方）
    NEW_COUNTS = { Hash: "0..1", String: "0..1", Array: "0..2", Object: "0", Set: "0..1", Regexp: "1..2" }.freeze
    # new がキーワード引数を受け取るクラス。多すぎる引数の数に、キーワードを入れない（ほかのクラスでは、1つの Hash として数える）
    NEW_KEYWORDS = %i[Hash String Regexp].freeze
    # 1つずつ呼んでも同じに出力するもの
    OUTPUT = %i[p puts print].freeze
    # 場合分けの文面の長さの上限。ブロックは枝の数だけ写すので、入れ子になると長くなる
    LIMIT = 20_000

    private

    def plan
      return unless @nodes.any?(Prism::SplatNode)
      return if helpers_redefined? || code.match?(/\bruby2_keywords\b/n)

      # `*x` は x.to_a を呼ぶ。このファイルが定義していれば、配列だと分かるものだけを書き換える
      @own_to_a = splat_differs?
      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      @nodes.each do |n|
        case n
        when Prism::CallNode, Prism::SuperNode, Prism::YieldNode then call(n) if splat?(n.arguments)
        when Prism::ReturnNode, Prism::NextNode, Prism::BreakNode
          args = n.arguments
          @edits[args] = -> { splat_array_text(args.arguments) } if splat?(args) && !heredocs_in?(args) && plain_splats?(args.arguments)
        when Prism::MultiWriteNode
          v = n.value
          @edits[v] = -> { splat_array_text(v.elements) } if v.is_a?(Prism::ArrayNode) && v.opening_loc.nil? && v.elements.any?(Prism::SplatNode) && v.elements.none? { |a| a.is_a?(Prism::SplatNode) && a.expression.nil? } && !heredocs_in?(v) && plain_splats?(v.elements)
        end
      end
    end

    # n が呼びうる、このファイルの def
    def called(n)
      return @defs.fetch(enclosing(n, Prism::DefNode)&.name, []) if n.is_a?(Prism::SuperNode)
      return [] if n.is_a?(Prism::YieldNode)
      return @defs.fetch(n.name, []) unless n.name == :new

      r = n.receiver
      own = @nodes.grep(Prism::ClassNode).select { |c| r.is_a?(Prism::ConstantReadNode) && c.name == r.name }
      own.empty? ? [] : @defs.fetch(:initialize, [])
    end

    def splat?(args) = !args.nil? && args.arguments.any?(Prism::SplatNode) && args.arguments.none? { |a| a.is_a?(Prism::SplatNode) && a.expression.nil? }

    # `*x` が、組み込みの to_a を呼ぶか、配列の要素を並べるだけか
    def plain_splats?(elements) = !@own_to_a || elements.grep(Prism::SplatNode).all? { |a| a.expression.is_a?(Prism::ArrayNode) || rest_name([a]) }

    def call(n)
      return if heredocs_in?(n) || (n.is_a?(Prism::CallNode) && (n.attribute_write? || n.variable_call?))
      # 受け手の定数が読めなければ、引数より先に NameError になる
      return if n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantPathNode) && code.match?(/\bprivate_constant\b/n)
      return if converted_block?(n)

      return @edits[n] = -> { overfull_text } if overfull?(n)

      as = n.arguments.arguments.flat_map { |a| spread(a) }
      if n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr_reader attr_accessor attr_writer].include?(n.name)
        as = as.map { |a| a.is_a?(String) ? a.sub(/\A"(.*)"\z/, ':\1') : a }.flat_map { |a| (a.is_a?(Prism::SplatNode) && (a.expression.is_a?(Prism::ConstantReadNode) || a.expression.is_a?(Prism::LocalVariableReadNode)) && constant_names(a.expression)) || [a] }
      end
      kw = as.pop if as.last.is_a?(Prism::KeywordHashNode)
      return if as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      return unless kw.nil? || kw.elements.all? { |e| e.is_a?(Prism::AssocNode) ? constant?(e.key) && (e.value.is_a?(Prism::ImplicitNode) || read_only?(e.value)) : read_only?(e.value) }

      return unless plain_splats?(as)
      # lambda の数の合わない呼び出しの「given」も、CRuby は違う数を書くことがある
      return if (miscounted?(n) || kw) && n.is_a?(Prism::CallNode) && %i[call () []].include?(n.name) && called(n).empty? && code.match?(/->|\blambda\b/n)

      return if kw && uncopied?(n)

      splats = as.grep(Prism::SplatNode)
      if splats.empty?
        # 要素の並びが文面で決まる
        return if miscounted?(n) && !called(n).all? { |d| takes(d).then { |min, max| as.size >= min && (max.nil? || as.size <= max) } }

        if n.is_a?(Prism::CallNode) && n.name == :[]= && as.size == 2 && kw.nil?
          return @edits[n.arguments] = -> { [sent_index(text(as[0])), text(as[1])].join(", ") }
        end
        return @edits[n.arguments] = -> { [*as, kw].compact.map { text(_1) }.join(", ") } unless as.empty? && kw.nil?

        @edits[n] = -> { "(#{bare_call(n, receiver_text(n), as.map { text(_1) }, kw, (text(n.block) if !n.is_a?(Prism::YieldNode) && n.block))})" }
        return
      end
      return if kept?(n, as, kw) || (enclosing(n, Prism::DefNode).nil? && DEFINING.include?(n.is_a?(Prism::CallNode) ? n.name : nil))

      return @edits[n.arguments] = -> { "*#{splat_array_text(as)}" } if kw.nil? && !miscounted?(n) && kept?(n, splats.first(1), kw)

      @edits[n] = -> { dispatch(n, as, kw) }
    end

    # `f(*a, &x)` の x が、自作の to_proc を持つかもしれないか。a を配列に入れる前に、to_proc が a を書き換えることがある
    def converted_block?(n)
      x = !n.is_a?(Prism::YieldNode) && n.block.is_a?(Prism::BlockArgumentNode) ? n.block.expression : nil
      return false if x.nil? || x.is_a?(Prism::SymbolNode) || (x.is_a?(Prism::LocalVariableReadNode) && x.name == enclosing(n, Prism::DefNode)&.parameters&.block&.name)

      @nodes.grep(Prism::DefNode).any? do |d|
        next false unless d.is_a?(Prism::DefNode) && d.name == :to_proc

        descendants(d).any? do |m|
          (m.class.name.match?(/Write|Target/) || (m.is_a?(Prism::CallNode) && !(m.receiver.nil? && QUIET.include?(m.name)))) && enclosing(m, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d)
        end
      end
    end

    # to_proc の中で呼んでも、ほかの値を変えない名前
    QUIET = %i[puts p print proc lambda method].freeze

    # `*[a, b]` は a と b、`*nil` は何もない
    def spread(a)
      return [a] unless a.is_a?(Prism::SplatNode)

      e = a.expression
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
      return [] if e.is_a?(Prism::NilNode)
      return e.elements.map { name_text(_1) } if e.is_a?(Prism::ArrayNode) && e.opening&.match?(/\A%[wi]/)
      return [a] unless e.is_a?(Prism::ArrayNode) && e.opening&.start_with?("[") && e.elements.none?(Prism::KeywordHashNode)

      e.elements.flat_map { spread(_1) }
    end

    # `attr_reader *NAMES` の NAMES が、1度だけ代入した Symbol・String の並びなら、その中身
    def constant_names(c)
      ws = @nodes.of(Prism::ConstantWriteNode, Prism::LocalVariableWriteNode).select { |w| (w.is_a?(Prism::ConstantWriteNode) || w.is_a?(Prism::LocalVariableWriteNode)) && w.name == c.name }
      v = ws[0]&.value
      v = v.receiver if v.is_a?(Prism::CallNode) && v.name == :freeze && v.arguments.nil?
      return nil unless ws.size == 1 && v.is_a?(Prism::ArrayNode) && ws[0].location.start_offset < c.location.start_offset && v.elements.all? { |x| x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) } && still_strings?(v.elements)
      return nil if @nodes.grep(Prism::CallNode).any? { |n| !n.receiver.nil? && n.receiver.class == c.class && n.receiver.name == c.name && !%i[each map size].include?(n.name) }

      v.elements.map { _1.unescaped.to_sym.inspect }
    end

    # `%w[a b]`・`%i[a b]` の要素を、外に出して書いた文面
    def name_text(x) = x.is_a?(Prism::SymbolNode) ? x.unescaped.to_sym.inspect : x.unescaped.inspect

    # harness/ast.rb の splat_call が読む形: このファイルのクラスだけが持つメソッドを、最後の引数の `*xs` で呼ぶ
    def kept?(n, as, kw)
      return false unless n.is_a?(Prism::CallNode) && n.block.nil? && kw.nil? && !n.safe_navigation? && as.count { _1.is_a?(Prism::SplatNode) } == 1 && as.last.is_a?(Prism::SplatNode)
      return false if BUILTIN[n.name] || !n.name.match?(/\A[a-z_]\w*[?!]?\z/)

      ds = @defs.fetch(n.name, [])
      return false if ds.empty? || ds.any? { |d| keywords?(d) || singleton_def?(d) || owner_class(d).nil? }
      # 数が合わないときの例外の文が、CRuby と違いうる
      return false if miscounted?(n) && !ds.all? { |d| takes(d).then { |min, max| max.nil? && min <= as.size - 1 } }
      return !n.receiver.is_a?(Prism::ConstantReadNode) && !n.receiver.is_a?(Prism::ConstantPathNode) if n.receiver

      d = enclosing(n, Prism::DefNode)
      !d.nil? && d.name != :initialize && !singleton_def?(d) && ds.any? { |x| owner_class(x).equal?(owner_class(d)) }
    end

    def keywords?(d) = !d.parameters.nil? && (!d.parameters.keywords.empty? || !d.parameters.keyword_rest.nil?)

    # --- 場合分けの文面 ---

    def dispatch(n, as, kw)
      still = as.all? { |a| still_argument?(a) || (a.is_a?(Prism::SplatNode) && rest_name([a])) } && (!n.is_a?(Prism::CallNode) || n.receiver.nil? || read_only?(n.receiver))
      setup = []
      recv = receiver_text(n)
      if n.is_a?(Prism::CallNode) && n.receiver && !still && !fixed_receiver?(n.receiver)
        r = temp
        setup << "#{r} = (#{recv})"
        recv = r
      end
      guard = n.is_a?(Prism::CallNode) && n.safe_navigation?

      # 前と後ろの、いつ読んでも同じ引数は、並べたままにする
      front = as.take_while { |a| !a.is_a?(Prism::SplatNode) && (still || constant?(a)) }
      back = as.drop(front.size).reverse.take_while { |a| !a.is_a?(Prism::SplatNode) && (still || constant?(a)) }.reverse
      middle = as[front.size..(-1 - back.size)]
      list = rest_name(middle) if still && !blocks_write?(n)
      if list.nil?
        list = temp
        args = ["#{list} = #{middle.size == 1 && still && !blocks_write?(n) ? "Array(#{text(middle[0].expression)})" : splat_array_text(middle)}"]
      end
      front, back = [front, back].map { |xs| xs.map { |a| text(a) } }
      body = [*args, branches(n, recv, list, front, back, kw)].join("; ")
      body = "#{recv}.nil? ? nil : (#{body})" if guard
      out = "(#{[*setup, body].join("; ")})"
      # 何行もあるブロックは、枝の数だけ写すと行の数が変わる
      lines = @src.byteslice(n.location.start_offset, n.location.length).count("\n")
      out.bytesize > LIMIT || out.count("\n") > lines ? inner(n) : out
    end

    def branches(n, recv, list, front, back, kw)
      block = text(n.block) if !n.is_a?(Prism::YieldNode) && n.block
      name = n.is_a?(Prism::CallNode) ? n.name : nil
      if OUTPUT.include?(name) && n.receiver.nil? && n.block.nil? && kw.nil? && front.empty? && back.empty? && !@defs.key?(name)
        x = temp
        each = "#{list}.each { |#{x}| #{name}(#{x}) }"
        return name == :p ? "#{list}.empty? ? p() : #{each}; #{list}.size > 1 ? #{list} + [] : #{list}[0]" : "#{list}.empty? ? #{name}() : #{each}; nil"
      end

      # `&(式)` は、数の合わない引数の例外より先に動く
      quiet = n.is_a?(Prism::YieldNode) || quiet_block?(n.block)
      fixed = front.size + back.size
      min, max, error, short = arity(n)
      short ||= error
      given = "(given \#{#{list}.size#{" + #{fixed}" if fixed.positive?}#{" + 1" if kw && !takes_new_keywords?(n)}}, expected"
      out = ([min - fixed, 0].max..[max - fixed, 0].max).map do |k|
        next "#{list}.size == #{k} ? raise(ArgumentError, \"wrong number of arguments #{given} #{short})\") : " if short && kw.nil? && quiet && k + fixed < called(n).map { takes(_1)[0] }.max && called(n).any? { keywords?(_1) }

        "#{list}.size == #{k} ? #{bare_call(n, recv, [*front, *Array.new(k) { "#{list}[#{_1}]" }, *back], kw, block)} : "
      end
      last = if error && kw.nil? && quiet && !miscounted?(n) then "raise(ArgumentError, \"wrong number of arguments #{given} #{error})\")"
             else wrong_count(n, recv, given, kw) || any_count(n, recv, front, list, back, kw) || "#{PREFIX}out_of_model(\"*x with more than #{[max - fixed, 0].max} elements\")"
             end
      out = out.join + last
      if %i[push append].include?(name) && n.receiver && n.block.nil? && kw.nil? && !@defs.key?(name)
        all = [("[#{front.join(", ")}]" unless front.empty?), list, ("[#{back.join(", ")}]" unless back.empty?)].compact.join(" + ")
        out = "#{recv}.is_a?(Array) ? #{recv}.concat(#{all}) : #{out}"
      end
      out
    end

    # 受け手のある呼び出しは、いくつでも並べて送る（docs/decisions/2026-12-27-runtime-calls.md）。断られるかもしれない名前（private）と、例外の
    # 文の数が違いうる呼び出しは nil
    def any_count(n, recv, front, list, back, kw)
      return nil if !n.is_a?(Prism::CallNode) || n.receiver.nil? || n.block || kw || n.safe_navigation? || miscounted?(n) || !n.name.match?(/\A[a-z_]\w*[?!]?\z/)
      return nil if Object.private_method_defined?(n.name) && !@defs.key?(n.name)
      return nil if n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode) || code.match?(/\b(?:private|protected|method_missing)\b/n) || @defs.fetch(n.name, []).any? { |d| owner_class(d).nil? }

      all = [("[#{front.join(", ")}]" unless front.empty?), list, ("[#{back.join(", ")}]" unless back.empty?)].compact.join(" + ")
      "(:#{PREFIX}arm; #{recv}.__send__(:#{n.name}, *(#{all})))"
    end

    # 組み込みのクラスの new と、受け手がこのファイルのクラスの値の呼び出しで、引数が多すぎるときの ArgumentError。決められなければ nil
    def wrong_count(n, recv, given, kw)
      return nil if !n.is_a?(Prism::CallNode) || n.block || miscounted?(n)
      # キーワード引数の値は、例外の前に決まる
      return nil if kw && !kw.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.value && !e.value.is_a?(Prism::ImplicitNode) }

      ds = called(n)
      if n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && ds.empty?
        expected = NEW_COUNTS[n.receiver.name] or return nil
        return "(#{"[#{kw.elements.map { text(_1.value) }.join(", ")}]; " if kw}raise(ArgumentError, \"wrong number of arguments #{given} #{expected})\"))"
      end
      return nil if kw || n.receiver.nil? || BUILTIN[n.name] || ds.empty? || ds.any? { |d| asks_keyword?(d) || singleton_def?(d) || !owner_class(d).is_a?(Prism::ClassNode) || !unconditional?(d) || owner_class(d).location.start_offset > n.location.start_offset } || code.match?(/\bmethod_missing\b|\bprivate\b|\bprotected\b|\bdefine_method\b/n)

      return nil if ds.map { owner_class(_1).name }.uniq.size < ds.size || ds.any? { |d| takes(d)[1].nil? } || ds.any? { |d| (up = owner_class(d).superclass) && !up.is_a?(Prism::ConstantReadNode) }

      ks = ds.map { [owner_class(_1), *takes(_1)] }
      # 上下のクラスの両方が定義していれば、数え方が同じときだけ
      return nil if ks.map { _1.drop(1) }.uniq.size > 1 && ks.any? { |c, *| c.superclass }

      tests = ks.group_by { _1.drop(1) }.map do |(min, max), cs|
        "#{cs.map { "#{recv}.is_a?(#{_1[0].name})" }.join(" || ").then { cs.size > 1 ? "(#{_1})" : _1 }} ? raise(ArgumentError, \"wrong number of arguments #{given} #{min == max ? max : "#{min}..#{max}"})\") : "
      end
      "#{tests.join}#{PREFIX}out_of_model(\"*x with too many elements\")"
    end

    def takes_new_keywords?(n) = n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && NEW_KEYWORDS.include?(n.receiver.name)

    def asks_keyword?(d) = !d.parameters.nil? && (d.parameters.keywords.any?(Prism::RequiredKeywordParameterNode) || d.parameters.keyword_rest.is_a?(Prism::NoKeywordsParameterNode))

    # 数える引数の数の下限と上限と、上限より多いときの ArgumentError の「expected」（呼ぶメソッドが1つに決まらなければ nil）
    def arity(n)
      return [0, many, nil] if n.is_a?(Prism::YieldNode)

      ds = called(n)
      builtin = n.is_a?(Prism::SuperNode) || (BUILTIN[n.name] && !(n.name == :new && !ds.empty?) && !(n.receiver.nil? && !ds.empty?))
      sizes = ds.map { |d| takes(d) }
      sizes << builtin_sizes(n) if builtin || ds.empty?
      # キーワード引数を持つメソッドの、数の合わない呼び出しは、KeywordPass が読めない
      kw = ds.any? { |d| keywords?(d) }
      least = kw || ds.empty? ? sizes.map(&:first).min : 0
      if sizes.any? { _1[1].nil? }
        # `def f(a, *, **)` に足りないとき
        short = "#{sizes[0][0]}+" if kw && fixed_target?(n, ds, builtin)
        return [short ? 0 : least, many, nil, short]
      end

      top = sizes.map(&:last).max
      return [least, kw || ds.empty? || miscounted?(n) ? top : top + 2, nil] unless fixed_target?(n, ds, builtin)

      min, max = sizes[0]
      [0, max, min == max ? max.to_s : "#{min}..#{max}"]
    end

    # レシーバのない呼び出しで、呼ぶのがトップレベルの1つの def と決まるか
    def fixed_target?(n, ds, builtin) = ds.size == 1 && !builtin && n.receiver.nil? && !asks_keyword?(ds[0]) && owner_class(ds[0]).nil? && unconditional?(ds[0])

    # いくつでもよい引数を並べる数の上限。このファイルのブロックや def が、それより多く受け取るなら、その数
    def many
      @many ||= [MANY, [@nodes.grep(Prism::ParametersNode).reject { |p| enclosing(p, Prism::ClassNode)&.name&.to_s&.include?(PREFIX) }.map { |p| p.requireds.size + p.optionals.size + p.posts.size }.max || 0, WIDEST].min].max
    end

    def builtin_sizes(n)
      return [0, FEW] unless n.is_a?(Prism::CallNode)

      found = n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) ? NEW_LIMITS[n.receiver.name] : LIMITS[n.name]
      found || [0, VARIADIC.include?(n.name) ? many : FEW]
    end

    # def が受け取る引数の数の、下限と上限（`*r` か `...` があれば nil）
    def takes(d)
      p = d.parameters or return [0, 0]
      min = p.requireds.size + p.posts.size
      [min, p.rest.nil? && !p.keyword_rest.is_a?(Prism::ForwardingParameterNode) ? min + p.optionals.size : nil]
    end

    def receiver_text(n) = n.is_a?(Prism::CallNode) && n.receiver ? text(n.receiver) : nil

    def fixed_receiver?(r) = constant?(r) || r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

    # 代入し直さない `*xs` の引数だけなら、その名前。中身はいつも配列
    def rest_name(middle)
      return nil unless middle.size == 1 && middle[0].expression.is_a?(Prism::LocalVariableReadNode)

      v = middle[0].expression
      d = enclosing(v, Prism::DefNode)
      ps = d&.parameters or return nil
      param = [ps.rest, *ps.requireds].compact.find { |x| x.respond_to?(:name) && x.name == v.name }
      return nil unless param.is_a?(Prism::RestParameterNode) || (param && @counter.lists[[owner_class(d)&.name, d.name, v.name]])
      return nil if descendants(d).any? { |x| x.respond_to?(:name) && x.name == v.name && x.class.name.match?(/LocalVariable(?!Read)|Parameter/) && !x.equal?(param) }

      v.name.to_s
    end

    # `&(…)` の式は、引数を読んだ後に動く
    def blocks_write?(n)
      b = n.is_a?(Prism::YieldNode) ? nil : n.block
      b.is_a?(Prism::BlockArgumentNode) && !(b.expression.nil? || read_only?(b.expression))
    end

    # args を並べた、`*` のない呼び出し
    def bare_call(n, recv, args, kw, block)
      list = args + (kw ? [text(kw)] : [])
      return "yield(#{list.join(", ")})" if n.is_a?(Prism::YieldNode)

      unless block.nil?
        n.block.is_a?(Prism::BlockArgumentNode) ? list << block : body = " #{block}"
      end
      return "super(#{list.join(", ")})#{body}" if n.is_a?(Prism::SuperNode)

      if n.name == :[] && n.opening == "["
        return "#{recv}[#{list.join(", ")}]"
      elsif !n.name.match?(/\A[A-Za-z_]\w*[?!]?\z/)
        return "(#{recv} #{n.name} #{list[0]})" if list.size == 1 && CallPass::BINARY.include?(n.name) && block.nil?
        return "#{PREFIX}out_of_model(\"a call of #{n.name} with #{list.size} arguments\")" if CallPass::BINARY.include?(n.name)
      end
      # `x.[]=()` は読めない（代入の右辺がない）
      return "#{PREFIX}out_of_model(\"a call of []= with #{list.size} arguments\")" if n.name == :[]= && list.size < 2

      "#{"#{recv}." if recv}#{n.name}(#{list.join(", ")})#{body}"
    end
  end

  # `when *xs` を持つ case と、`case` の後に何も書かない case と、harness/ast.rb の case が読まないパターン（クラス・nil・変数など）を持つ case を、if にする。
  # `when A, *xs` は、書いた順に `A === v`、xs の中身の `x === v` を調べる。
  #
  # `when 2` の `2 === v` は、v が数でなければ `v == 2` を呼ぶ。意味論の `case` はメソッドを呼ばないので、ファイルが `==` を定義するか
  # Comparable を include していれば、数のパターンを持つ case も if にする（docs/decisions/2026-12-24-case-when-equality.md）
  class CasePass < Pass
    NUMBERS = [Prism::IntegerNode, Prism::FloatNode].freeze

    private

    def plan
      # 組み込みの値の `x === v` は、このファイルが定義した `==` を呼ぶことがある
      own = own_to_a? || helpers_redefined? || @nodes.grep(Prism::DefNode).any? { |n| %i[== ===].include?(n.name) } || code.match?(/\binclude Comparable\b/n)
      asked = @nodes.grep(Prism::DefNode).any? { |n| n.name == :== } || code.match?(/\binclude\b[^\n;]*\bComparable\b/n)
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == :=== } && code.match?(/\bprivate\b/n)

      @nodes.grep(Prism::CaseNode).each do |c|
        cs = c.conditions.flat_map(&:conditions)
        splat = cs.any?(Prism::SplatNode)
        asks = asked && !c.predicate.nil? && cs.any? { number?(_1) }
        next unless c.predicate.nil? || splat || asks || cs.any? { |e| !literal?(e) }
        next if heredocs_in?(c.predicate || c.conditions[0].conditions[0]) || cs.any? { heredocs_in?(_1) } || (own && splat)

        # 呼んだ `==`・`===` やパターンの式が、読み直す変数を書き換えることがある
        again = constant?(c.predicate) || (read_only?(c.predicate) && !own && cs.all? { quiet?(_1) }) if c.predicate
        t = temp if c.predicate && !again
        c.conditions.each_with_index { |w, i| @edits[w] = -> { when_text(c, w, i, t) } }
        @edits[c] = -> { "(#{"#{t} = (#{text(c.predicate)}); " if t}#{render(c.predicate ? c.predicate.location.end_offset : c.case_keyword_loc.end_offset, c.location.end_offset, [*c.conditions, c.else_clause].compact)})" }
      end
    end

    # 評価しても何も書き換えないパターン
    def quiet?(e)
      e = e.expression if e.is_a?(Prism::SplatNode)
      read_only?(e) || literal?(e) || e.is_a?(Prism::RegularExpressionNode) || e.is_a?(Prism::ConstantReadNode) || e.is_a?(Prism::ConstantPathNode)
    end

    def number?(e) = NUMBERS.any? { e.is_a?(_1) }

    # harness/ast.rb の case が、そのまま読むパターン
    def literal?(e)
      case e
      when Prism::SymbolNode, Prism::IntegerNode, Prism::StringNode then true
      when Prism::RangeNode
        ends = [e.left, e.right].compact
        !ends.empty? && (ends.all? { number?(_1) } || ends.all?(Prism::StringNode))
      else false
      end
    end

    # `C === v` と書かずに `v.is_a?(C)` と書くクラス・モジュール（このファイルが `===` を定義していないとき）
    KINDS = (%i[Integer Float String Symbol Array Hash Range Proc NilClass TrueClass FalseClass Numeric Comparable Enumerable Kernel Struct
                Enumerator Set Rational Complex Method] + CORE_ERRORS).freeze

    def kind?(e)
      return false unless e.is_a?(Prism::ConstantReadNode)

      @own_case_eq = @nodes.grep(Prism::DefNode).any? { |n| %i[=== is_a?].include?(n.name) } || code.match?(/:===|\bBasicObject\b/n) if @own_case_eq.nil?
      !@own_case_eq && @nodes.grep(Prism::ConstantWriteNode).none? { |n| n.name == e.name } &&
        (KINDS.include?(e.name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == e.name })
    end

    def when_text(c, w, i, t)
      v = t || (c.predicate && text(c.predicate))
      tests = w.conditions.map { |e| test_text(c, e, v) }
      last = w.conditions.last.location.end_offset
      gap = "\n" * @src.byteslice(w.location.start_offset, last - w.location.start_offset).count("\n")
      "#{i.zero? ? "if" : "elsif"} #{tests.join(" || ")}".b + (gap.empty? ? "" : " #{"then" unless w.then_keyword_loc}#{gap}") + render(last, w.location.end_offset, [w.statements].compact)
    end

    # パターン e を v（`case` の後に何も書かなければ nil）に当てる式
    def test_text(c, e, v)
      unless e.is_a?(Prism::SplatNode)
        return "#{v}.is_a?(#{e.name})" if v && !c.predicate.is_a?(Prism::IntegerNode) && kind?(e)

        left = left_text(e)
        return v ? "(#{left} === #{v})" : left
      end

      x = temp
      "Array(#{text(e.expression)}).any? { |#{x}| #{"#{x} === #{v}" if v}#{x unless v} }"
    end

    def left_text(e) = constant?(e) || e.is_a?(Prism::ConstantReadNode) || e.is_a?(Prism::ConstantPathNode) ? text(e) : "(#{text(e)})"
  end
  # 受け取ったブロックを組み込みのメソッドに渡す `xs.map(&b)` を、`(b.nil? ? xs.map : xs.map { |x| b.call(x) })` にする。
  # 意味論は、Proc を渡せる組み込みのメソッドが限られる。ブロックに渡る値の数がいつも同じメソッドだけをブロックに直し、ほかは `&b` のまま残す
  class BlockPass < Pass
    # どの組み込みのクラスでも、ブロックに値を1つ渡すもの（Hash の select・reject などは2つ渡す）と、2つ渡すもの
    ONE = %i[each map collect flat_map collect_concat map! collect! times upto downto step reverse_each each_char each_line each_byte each_key each_value sort_by sort_by! group_by partition find detect
             find_index index rindex rfind filter_map take_while drop_while min_by max_by sum count any? all? none? one? each_entry transform_values transform_keys each_index uniq].freeze
    TWO = %i[each_with_index inject reduce sort max min].freeze
    # ブロックなしで Hash に呼ぶと、値を2つ渡す Enumerator を返すもの
    PAIRS = %i[select filter reject select! filter! reject! delete_if keep_if].freeze
    # 渡すブロックがなければ `&b` を外してよいだけのもの
    OTHERS = %i[first last size length include? member? key? has_key? value? key insert push append unshift prepend concat slice values_at at split chars bytes lines chomp strip center ljust rjust round floor ceil
                entries to_a keys values join reverse rotate take drop delete delete_at sample shuffle compact flatten fetch dig product zip cycle select filter reject merge sub gsub scan match match? tr
                squeeze upcase downcase capitalize swapcase start_with? end_with? divmod succ].freeze

    private

    def plan
      # ファイルの each が、値をいくつ渡すか分からない
      return if helpers_redefined? || code.match?(/\b(?:Enumerable|Enumerator|Comparable|binding|arity|parameters|lambda\?)(?!\w)|\bEnumerator__sr_|\b(?:to_enum|enum_for)\b/n)
      # `xs.each_with_index.map(&b)` や `h.select.count(&b)` の b には、値が2つ渡る
      return if @nodes.grep(Prism::CallNode).any? { |n| n.block.nil? && (PAIRS + %i[each_with_index with_index each_with_object with_object]).include?(n.name) }

      # Hash の map などは、引数が2つの lambda にだけ、キーと値を分けて渡す。lambda かどうかを見て呼び分けるのは harness/ast_block_pass.rb
      ones = code.match?(/->|\blambda\b|\bmethod\b/n) ? [] : ONE
      # Hash の min・max は、受け手のクラスを見て呼び分ける（同じく ast_block_pass.rb）
      twos = TWO - %i[min max]
      defs = @nodes.grep(Prism::DefNode).to_h { [_1.name, true] }
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.receiver && !n.safe_navigation? && (ones + twos + OTHERS).include?(n.name) && !defs[n.name] && !heredocs_in?(n) && (b = received_block(n))

        @edits[n] = lambda do
          args = n.arguments ? render(n.arguments.location.start_offset, n.arguments.location.end_offset, [n.arguments]) : ""
          call = "#{text(n.receiver)}.#{n.name}"
          with = if ONE.include?(n.name) then "(#{args}) { |#{x = temp}| #{b}.call(#{x}) }"
                 elsif TWO.include?(n.name) then "(#{args}) { |#{x = temp}, #{y = temp}| #{b}.call(#{x}, #{y}) }"
                 else "(#{[args, "&#{b}"].reject(&:empty?).join(", ")})"
                 end
          out = "(#{b}.nil? ? #{call}(#{args}) : #{call}#{with})"
          out.include?("\n") || out.bytesize > SplatPass::LIMIT ? inner(n) : out
        end
      end
    end

    # 渡しているのが、受け取ったまま代入し直していない `&b` なら、その名前
    def received_block(n)
      v = n.block.is_a?(Prism::BlockArgumentNode) ? n.block.expression : nil
      return nil unless v.is_a?(Prism::LocalVariableReadNode)

      d = enclosing(n, Prism::DefNode)
      return nil unless d&.parameters&.block&.name == v.name && descendants(d).none? { |x| x.respond_to?(:name) && x.name == v.name && x.class.name.match?(/LocalVariable(?!Read)|RequiredParameter/) }

      v.name
    end
  end
end
