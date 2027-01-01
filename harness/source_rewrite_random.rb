# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # 乱数を使っていても、どの値が出ても同じ結果になる使い方（docs/decisions/2026-12-25-random-uses.md）。
  # 種を渡した乱数の列も CRuby と Spinel で違うので、値そのものは読まない。
  #
  #   rand(2) > 5              false
  #   rand(1)                  0
  #   Random.new(1).rand.class Float
  #   xs.shuffle.sort          __sr_random_shuffle_sort(xs)    （中身が全部 Integer か、違う String のときだけ。ほかは対象外で止める）
  #   xs.sample                __sr_random_sample(xs)          （要素が1つ以下のときだけ。ほかは対象外で止める）
  #
  # ほかの使い方が残っていれば、いままでどおり読まない
  class RandomPass < Pass
    include Prelude

    PICKS = %i[sample shuffle shuffle!].freeze
    DRAWS = %i[rand random_number].freeze
    NAMES = (PICKS + DRAWS + %i[srand]).freeze
    CHECK = "#{PREFIX}random_array".freeze
    # 名前 => [仮引数, 本体]。本体の xs は、確かめた後の配列
    HELPERS = {
      sample: ["", "xs.size > 1 ? stop : xs[0]"],
      sample_class: ["", "xs.all? { |x| x.class == xs[0].class } ? xs[0].class : stop"],
      sample_nil: ["", "xs.all? { |x| x.nil? } ? true : xs.any? { |x| x.nil? } ? stop : false"],
      sample_in: ["", "xs.all? { |x| x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(String) || x.is_a?(Symbol) || x.nil? } ? !xs.empty? : stop"],
      sample_n: [", n", "count; n == 0 || xs.empty? ? [] : xs.size == 1 ? [xs[0]] : stop"],
      sample_size: [", n", "count; n < xs.size ? n : xs.size"],
      sample_sort: [", n", "count; n == 0 ? [] : n >= xs.size && plain ? xs.sort : stop"],
      shuffle: ["", "xs.size > 1 ? stop : xs.size == 1 ? [xs[0]] : []"],
      shuffle_size: ["", "xs.size"],
      shuffle_sort: ["", "plain ? xs.sort : stop"],
      shuffle_bang: ["", "raise(FrozenError, \"can't modify frozen Array: \#{xs.inspect}\") if xs.frozen?; xs.size > 1 ? stop : xs"]
    }.freeze
    WORDS = {
      stop: "#{PREFIX}out_of_model(\"a value that depends on a random number\")",
      count: "#{PREFIX}out_of_model(\"a random sample with a size that is not an Integer\") unless n.is_a?(Integer); raise(RangeError, \"bignum too big to convert into 'long'\") if n > 9223372036854775807 || n < -9223372036854775808; raise(ArgumentError, \"negative sample number\") if n < 0",
      plain: "(xs.all? { |x| x.is_a?(Integer) } || (xs.all? { |x| x.is_a?(String) } && xs.uniq.size == xs.size))"
    }.freeze
    # 出うる値の範囲。最大の値が出ないときは open
    Draw = Struct.new(:type, :lo, :hi, :open) do
      def one? = type == "Integer" && lo == hi

      # どの値でも同じなら、その真偽
      def compare(op, c)
        case op
        when :< then hi < c || (open && hi == c) ? true : (lo >= c ? false : nil)
        when :<= then hi <= c ? true : (lo > c ? false : nil)
        when :>= then flip(compare(:<, c))
        when :> then flip(compare(:<=, c))
        when :== then lo > c || hi < c || (open && hi == c) ? false : (one? ? true : nil)
        when :!= then flip(compare(:==, c))
        end
      end

      def flip(v) = v.nil? ? nil : !v
    end
    # 乱数の列を渡さなくても、ふつうは答えの決まる関数
    FIXED = %i[shuffle_size sample_size sample_in shuffle_sort].freeze
    REVERSED = { :< => :>, :<= => :>=, :> => :<, :>= => :<=, :== => :==, :!= => :!= }.freeze

    # どの値が出ても同じ結果になると、文面から言い切れるか
    def settled?
      plan
      !@used.nil? && (@used - FIXED).empty?
    rescue GiveUp
      false
    end

    private

    def plan
      return unless @src.match?(/\b(?:rand|srand|random_number|sample|shuffle)\b/n)

      @used = []
      raise GiveUp if shadowed?
      @drawn = {}.compare_by_identity
      @gone = {}.compare_by_identity
      calls = @nodes.grep(Prism::CallNode)
      calls.each { |c| draw_use(c, draw(c)) if DRAWS.include?(c.name) }
      calls.each { |c| same_seed(c) if %i[== !=].include?(c.name) }
      drawn_variables
      calls.each { |c| pick_use(c) if PICKS.include?(c.name) && c.receiver && !c.safe_navigation? && c.block.nil? }
      calls.each { |c| seed_use(c) if c.name == :srand }
      generators
      # 値を決められない使い方が残っていれば、ファイルは読めない。一部だけ直すと、残りの乱数の列がずれる
      raise GiveUp if calls.any? { |c| left?(c) } || @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == :Random && !inside_edit?(n) }
      prepend_definitions { definitions } if @used.any?
    end

    # 同じ名前のメソッドを、ファイルが定義するか、名前で呼ぶか
    def shadowed?
      # Array を継承したクラスや、1つの配列だけに足したメソッドは、並べ替えた配列にはない
      return true if code.match?(/<\s*(?:::)?Array\b|\bClass\.new\(\s*(?:::)?Array\b|\b(?:extend|prepend|define_singleton_method|singleton_class)\b|\bdef\s+(?!self\b)\w+\.|\bclass\s*<<(?!\s*self\b)/n)

      @nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).any? do |n|
        case n
        when Prism::DefNode then NAMES.include?(n.name)
        when Prism::SymbolNode then NAMES.include?(n.unescaped.to_sym)
        when Prism::ClassNode, Prism::ModuleNode then %w[Random Kernel Array].include?(n.constant_path.slice.delete_prefix("::"))
        when Prism::ConstantWriteNode then n.name == :Random
        end
      end
    end

    def left?(c) = (c.name == :srand || (DRAWS.include?(c.name) && (c.receiver.nil? || c.name == :rand))) && !inside_edit?(c)

    # n は、書き換えて消えるところの中にあるか（sample などの受け手と引数は、文面に残る）
    def inside_edit?(n)
      until n.nil?
        return true if @gone.key?(n)

        n = @parent[n]
      end
      false
    end

    # --- rand ---

    def draw_use(c, d)
      return if d.nil?

      up = @parent[c]
      if up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && up.block.nil? && !up.safe_navigation? && (v = asked(d, up))
        put(up, v, c)
      elsif up.is_a?(Prism::ArgumentsNode) && up.arguments.size == 1 && (call = @parent[up]).is_a?(Prism::CallNode) && (v = given(d, call))
        put(call, v, c)
      elsif d.one?
        put(c, d.lo.to_s, c)
      end
    end

    # `v = rand(10)` を一度だけ書き、使うところが全部決まった値になる変数
    def drawn_variables
      once.each do |name, w|
        next unless w.value.is_a?(Prism::CallNode) && DRAWS.include?(w.value.name) && !@drawn.key?(w.value) && (d = draw(w.value))

        reads = reads_of(name)
        next unless dropped?(w, reads)

        was = @edits.dup
        reads.each { |n| draw_use(n, d) }
        if reads.all? { |n| @drawn.key?(n) } then put(w.value, "nil", w.value)
        else
          @edits = was
          reads.each { |n| @drawn.delete(n) }
        end
      end
    end

    # `Random.new(5).rand(9) == Random.new(5).rand(9)`
    def same_seed(c)
      a = c.receiver
      b = c.arguments&.arguments&.first
      return unless [a, b].all? { |x| x.is_a?(Prism::CallNode) && DRAWS.include?(x.name) && seeded?(x.receiver) && !x.receiver.arguments.nil? && draw(x) } && a.slice == b.slice

      put(c, (c.name == :==).to_s, a)
    end

    # 代入 w の値を使わず、変数を読むところでは必ず w が動いた後か
    def dropped?(w, reads) = (@parent[@parent[w]].is_a?(Prism::ProgramNode) || !@parent[w].body.last.equal?(w)) && assigned?(w, reads)

    # 変数を読むところがどれも、w と同じ文の並びの中の、w より後にあるか
    def assigned?(w, reads) = reads.all? { |n| n.location.start_offset > w.location.start_offset && within_list?(n, @parent[w]) }

    def within_list?(n, list)
      n = @parent[n] until n.nil? || n.equal?(list)
      !n.nil?
    end

    def reads_of(name) = @nodes.grep(Prism::LocalVariableReadNode).select { |n| n.name == name }

    # 一度だけ書いたローカル変数（同じ名前の仮引数やブロックの引数もない）
    def once
      @once ||= @nodes.select { |n| n.respond_to?(:name) && n.class.name.match?(/LocalVariable.*(?:Write|Target)Node\z|ParameterNode\z/) }
                      .group_by(&:name).filter_map { |name, ws| [name, ws[0]] if ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && @parent[ws[0]].is_a?(Prism::StatementsNode) }.to_h
    end

    def put(node, value, draw)
      @edits[node] = -> { value }
      @gone[node] = @drawn[draw] = true
    end

    # rand(…) が受け手の呼び出しの値
    def asked(d, call)
      a = call.arguments&.arguments.to_a
      case call.name
      when :class then a.empty? ? d.type : nil
      when :nil? then a.empty? ? "false" : nil
      when :is_a?, :kind_of?, :instance_of?
        a.size == 1 && %w[Integer Float String NilClass].include?(a[0].slice) ? (a[0].slice == d.type).to_s : nil
      when :between? then a.size == 2 ? within(d, number(a[0]), number(a[1]), false) : nil
      when *REVERSED.keys then a.size == 1 && (c = number(a[0])) ? d.compare(call.name, c)&.to_s : nil
      end
    end

    # rand(…) が引数の呼び出しの値
    def given(d, call)
      if REVERSED.key?(call.name) && (c = number(call.receiver)) then d.compare(REVERSED[call.name], c)&.to_s
      elsif %i[include? member? cover? ===].include?(call.name) && (r = bare(call.receiver)).is_a?(Prism::RangeNode)
        within(d, number(r.left), number(r.right), r.exclude_end?)
      end
    end

    def within(d, lo, hi, excl)
      return nil if lo.nil? || hi.nil?

      a = d.compare(:>=, lo)
      b = d.compare(excl ? :< : :<=, hi)
      return "false" if false == a || false == b

      a && b ? "true" : nil
    end

    def bare(n) = n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? n.body.body[0] : n

    # 数のリテラルと、`2**70`・`2**70 - 1` の値
    def number(n)
      n = bare(n)
      return n.value if n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::FloatNode)
      return nil unless n.is_a?(Prism::CallNode) && %i[** + -].include?(n.name) && n.receiver && n.arguments&.arguments&.size == 1

      a, b = [n.receiver, n.arguments.arguments[0]].map { |x| number(x) }
      return nil unless a.is_a?(Integer) && b.is_a?(Integer) && (n.name != :** || b.between?(0, 200))

      a.public_send(n.name, b)
    end

    # rand の呼び出しが返しうる値。言い切れなければ nil
    def draw(c)
      a = c.arguments&.arguments.to_a
      return nil if a.size > 1 || c.block || c.safe_navigation?

      kernel = c.name == :rand && (c.receiver.nil? || c.receiver.slice == "Kernel")
      return nil unless kernel || generator?(c.receiver)
      return Draw.new("Float", 0.0, 1.0, true) if a.empty?

      r = bare(a[0])
      return range_draw(r) if r.is_a?(Prism::RangeNode)

      x = number(r)
      return nil if x.nil? || (x.is_a?(Float) && !x.finite?)

      kernel ? kernel_draw(x.to_i.abs) : own_draw(x)
    end

    # Kernel#rand は引数を整数にして絶対値をとる。0 なら 0 以上 1 未満の Float
    def kernel_draw(n) = n.zero? ? Draw.new("Float", 0.0, 1.0, true) : Draw.new("Integer", 0, n - 1, false)

    def own_draw(x)
      return nil unless x.positive?

      x.is_a?(Float) ? Draw.new("Float", 0.0, x, false) : Draw.new("Integer", 0, x - 1, false)
    end

    def range_draw(r)
      lo = number(r.left)
      hi = number(r.right)
      return nil unless lo.is_a?(Integer) && hi.is_a?(Integer)

      hi -= 1 if r.exclude_end?
      lo <= hi ? Draw.new("Integer", lo, hi, false) : nil
    end

    # 乱数の列を作るもの: `Random`・`Random.new(種)`・それを入れたローカル変数
    def generator?(n)
      return true if n.is_a?(Prism::ConstantReadNode) && n.name == :Random

      seeded?(n) || (n.is_a?(Prism::LocalVariableReadNode) && kept.key?(n.name))
    end

    def seeded?(n)
      n.is_a?(Prism::CallNode) && n.name == :new && n.block.nil? && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Random &&
        (a = n.arguments&.arguments.to_a).size <= 1 && a.all? { |x| (v = number(x)) && !(v.is_a?(Float) && !v.finite?) }
    end

    # 一度だけ `r = Random.new(種)` と書いた変数
    def kept = @kept ||= once.select { |name, w| seeded?(w.value) && assigned?(w, reads_of(name)) }

    # 使うところが全部決まった値になった `r = Random.new(種)` は、作らない
    def generators
      kept.each { |name, w| put(w.value, "nil", w.value) if dropped?(w, reads_of(name)) && reads_of(name).all? { |n| @drawn.key?(@parent[n]) } }
    end

    # 値を使わない `srand(種)`
    def seed_use(c)
      a = c.arguments&.arguments.to_a
      up = @parent[c]
      return unless (c.receiver.nil? || %w[Random Kernel].include?(c.receiver.slice)) && c.block.nil? && a.size == 1 && a[0].is_a?(Prism::IntegerNode)

      put(c, "nil", c) if up.is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || !up.body.last.equal?(c))
    end

    # --- sample・shuffle ---

    def pick_use(c)
      a = c.arguments&.arguments.to_a.dup
      if a.last.is_a?(Prism::KeywordHashNode)
        e = a.pop.elements
        kw = e[0]
        return unless e.size == 1 && e[0].is_a?(Prism::AssocNode) && e[0].key.slice == "random:" && (seeded?(e[0].value) || e[0].value.slice == "Random")
      end
      return if a.size > (c.name == :sample ? 1 : 0) || a.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::BlockArgumentNode) || heredocs_in?(x) } || heredocs_in?(c.receiver)

      up = @parent[c]
      tail = up.name if up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && up.arguments.nil? && up.block.nil? && !up.safe_navigation?
      helper, node = pick_helper(c, a, up, tail)
      @used << helper
      @gone[kw] = true if kw
      @edits[node] = -> { "#{PREFIX}random_#{helper}(".b + ([c.receiver] + a).map { |x| text(x) }.join(", ".b) + ")".b }
    end

    def pick_helper(c, args, up, tail)
      size = %i[size length].include?(tail)
      case c.name
      when :shuffle! then [:shuffle_bang, c]
      when :shuffle then size ? [:shuffle_size, up] : (tail == :sort ? [:shuffle_sort, up] : [:shuffle, c])
      else
        if args.any? then size ? [:sample_size, up] : (tail == :sort ? [:sample_sort, up] : [:sample_n, c])
        elsif tail == :class then [:sample_class, up]
        elsif tail == :nil? then [:sample_nil, up]
        elsif (call = member_call(c, up)) then [:sample_in, call]
        else [:sample, c]
        end
      end
    end

    # `xs.include?(xs.sample)`
    def member_call(c, up)
      return nil unless c.receiver.is_a?(Prism::LocalVariableReadNode) && up.is_a?(Prism::ArgumentsNode) && up.arguments.size == 1

      call = @parent[up]
      call if @nodes.grep(Prism::DefNode).none? { |d| d.name == :== } && call.is_a?(Prism::CallNode) && call.name == :include? && call.receiver.is_a?(Prism::LocalVariableReadNode) && call.receiver.name == c.receiver.name && call.block.nil?
    end

    def definitions
      check = "def #{CHECK}(xs, name); raise(NoMethodError, \"undefined method '\#{name}' for nil\") if xs.nil?; " \
              "raise(NoMethodError, \"undefined method '\#{name}' for an instance of \#{xs.class}\") if xs.class.to_s == \"Enum\" + \"erator\"; " \
              "#{PREFIX}out_of_model(\"a random choice from a value that is not an Array\") unless xs.is_a?(Array); xs; end;"
      @used.uniq.map { |h|
        params, body = HELPERS[h]
        name = h == :shuffle_bang ? "shuffle!" : h.to_s[/\A[a-z]+/]
        "def #{PREFIX}random_#{h}(xs#{params}); #{CHECK}(xs, \"#{name}\"); #{body.gsub(/\b(?:stop|count|plain)\b/) { WORDS[_1.to_sym] }}; end;"
      }.unshift(check).join(" ")
    end
  end
end
