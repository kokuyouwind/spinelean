# frozen_string_literal: true

require_relative "source_rewrite_generators"

module SourceRewrite
  # GeneratorPass が読めない `Enumerator.new { |y| … }`（docs/decisions/2026-12-25-enumerator-cursor.md）。
  #
  #   e = Enumerator.new { |y| puts "a"; y << 1 }
  #   → e = Enumerator__sr_Body.new(-> { Fiber.new { puts "a"; Fiber.yield([1]) } }).to_enum(:each)
  #
  # `each` は、作った Fiber を1つずつ進めて、受け取った値をブロックに渡す。ブロックの値は `y.yield` の値として本体に返す。
  # `e.next` は、続きの Fiber を1つ進める。意味論の Enumerator の `next` は初めから回し直すので、出力などが2度起こってしまう。
  # この Fiber は、後で FiberPass が読む。区切れないところで値を渡す本体は、動かしたとき対象外で止まる。
  class CursorPass < GeneratorPass
    BODY = "Enumerator#{PREFIX}Body"
    # この本体の値になる Enumerator::Yielder
    HANDLE = "Enumerator#{PREFIX}Handle"
    STEPS = { next: 0, peek: 0, rewind: 0, next_values: 0, peek_values: 0, feed: 1 }.freeze
    # 回さずに作る Enumerator が、もとと同じ値を1つずつ渡すもの。もとの Enumerator と見分けられない
    SAME = %i[with_object each_with_object map collect select filter filter_map reject flat_map collect_concat group_by partition min_by max_by minmax_by sort_by find detect find_index find_all
              each_entry take_while drop_while to_enum enum_for lazy dup clone chunk_while slice_when cycle map! select! reject!].freeze

    # 本体に rescue・ensure があるときの each。ブロックの例外は本体の `y << v` のところで起こり、break は本体の ensure を動かす
    GUARDED = "begin; while %<left>s; err = nil; begin; v = %<turn>s; rescue Exception => e; err = e; end; got = err ? %<fail>s : %<go>s; end; ensure; $#{PREFIX}many = nil; %<stop>s if %<left>s; end; "

    private

    def plan
      return unless code.match?(/\bEnumerator\.new\b/n)

      all = @nodes.grep(Prism::CallNode).select { |n| open_generator?(n) }
      return if all.empty? || code.gsub(/\.(?:size|feed|next_values|peek_values)\b/n, "").match?(REFLECT) || @src.include?("BasicObject") || reopened? || passes_to_each?
      return if @nodes.grep(Prism::DefNode).any? { |n| %i[to_enum yield].include?(n.name) }

      derive
      # 1つでも残るなら、全部をこの形にする（書き換えた後の文面では、GeneratorPass の判断が変わる）
      return if @derived.empty? && (all - simple_ones(all)).empty? && @nodes.grep(Prism::CallNode).none? { |n| raw_walk?(n) && rest_block?(n.block) }

      @stepped = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, STEPS.keys) }
      raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |n| ((@stepped && SAME.include?(n.unescaped.to_sym)) || n.unescaped == "size") }
      raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |n| STEPS.key?(n.unescaped.to_sym) }
      # 関数 enum_body は、Enumerator の each を2度途中まで動かして見分ける。自作の each を呼ぶ Enumerator では、その出力などが増える
      raise GiveUp if code.match?(/\b(?:to_enum|enum_for)\b/n)

      all.each { |n| open_one(n) }
      if @stepped
        steps
        results
        @nodes.grep(Prism::CallNode).each { |n| around(n.receiver, "unstepped") if copies?(n) && !@derived.key?(n) }
      end
      zips
      sizes
      spread
      answers if @answers
      prepend_definitions { definitions }
    end

    def open_generator?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Enumerator

      raise GiveUp unless n.block.is_a?(Prism::BlockNode) && arguments(n).size <= 1 && arguments(n).none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } && !heredocs_in?(n) && !matches?(n)

      ps = n.block.parameters
      raise GiveUp unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && ps.parameters&.compact_child_nodes&.size == 1 && ps.parameters.requireds[0].is_a?(Prism::RequiredParameterNode)

      true
    end

    # Enumerator から作る Enumerator。意味論の Enumerator は続きから1つずつ進めないので、next や size を呼ぶものは、もとの続きを進めながら
    # まとめるオブジェクト（SOURCES）を持つ BODY に置き換える
    DERIVED = { with_index: 0..1, each_with_index: 0..0, each_slice: 1..1, each_cons: 1..1, cycle: 0..1 }.freeze
    # feed を呼ぶファイルでは、配列と文字列から作るものも
    FED = { each_byte: 0..0, each_char: 0..0 }.freeze

    # 値がすぐ next などに渡るとわかるものだけを選ぶ。残りは意味論の Enumerator のままで、next を呼んだところで対象外で止まる
    def derive
      @derived = {}.compare_by_identity
      kinds = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, [:feed]) } ? DERIVED.merge(FED) : DERIVED
      return if kinds.each_key.any? { |k| defined_here?(k) }

      starts = @nodes.flat_map do |n|
        next [] unless n.is_a?(Prism::CallNode) && n.receiver && (STEPS.merge(size: 0)[n.name] == arguments(n).size || (raw_walk?(n) && rest_block?(n.block)))
        next [n.receiver] unless n.receiver.is_a?(Prism::LocalVariableReadNode)

        n.block ? [] : bindings(n.receiver).to_a.filter_map { |w| w.value if w.is_a?(Prism::LocalVariableWriteNode) }
      end
      while (n = starts.pop)
        next unless n.is_a?(Prism::CallNode) && kinds[n.name]&.cover?(arguments(n).size) && n.receiver && n.block.nil? && !n.safe_navigation?
        next if @derived.key?(n) || arguments(n).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

        @derived[n] = true
        starts << n.receiver
      end
      # with_index は2つの値を渡す
      @many = true if @derived.each_key.any? { |n| n.name.end_with?("with_index") }
      @derived.each_key { |n| @edits[n] = -> { "#{PREFIX}enum_#{n.name}(".b + [n.receiver, *arguments(n)].map { |x| text(x) }.join(", ".b) + ")".b } }
    end

    # もとの続き f から値を取り出す、続きから進むもの。Fiber と同じように、alive? の間は渡す値の配列を、終わったら回したメソッドの値を返す
    def sources
      stop = "#{PREFIX}out_of_model"
      failed = ->(on) { @guarded ? "def #{PREFIX}fail(e); #{on}; end; " : "" }
      made = ->(name, body) { "class Enumerator#{PREFIX}#{name}; def __sr_library = nil; def #{PREFIX}left? = !@over; #{body}end; " }
      kill = @guarded ? "def #{PREFIX}stop; @over = true; #{PREFIX}enum_stop(@f) if #{PREFIX}enum_left(@f); nil; end; " : ""
      packed = "got.size > 1 ? got : got[0]"
      again = failed.("take(#{PREFIX}enum_fail(@f, e))")
      out = +""
      out << "def #{PREFIX}enum_go(f, v) = f.is_a?(Fiber) ? f.resume(v) : f.#{PREFIX}go(v); def #{PREFIX}enum_left(f) = f.is_a?(Fiber) ? f.alive? : f.#{PREFIX}left?; "
      out << "def #{PREFIX}enum_fail(f, e) = f.is_a?(Fiber) ? f.raise(e) : f.#{PREFIX}fail(e); " if @guarded
      out << "def #{PREFIX}enum_stop(f) = f.is_a?(Fiber) ? f.kill : f.#{PREFIX}stop; " if @guarded
      out << made.("Index", "def initialize(f, i); @f = f; @i = i; @over = false; end; def #{PREFIX}go(v) = take(#{PREFIX}enum_go(@f, v)); #{kill}#{again}" \
                            "def take(got); unless #{PREFIX}enum_left(@f); @over = true; return got; end; i = @i; @i = i + 1; [#{packed}, i]; end; ")
      # each_slice は、渡し終えてから次の配列に替える。ブロックが例外を起こしたときは、同じ配列に足し続ける
      out << made.("Slice", "def initialize(f, n, e); @f = f; @n = n; @e = e; @buf = []; @over = false; end; #{kill}" \
                            "def #{PREFIX}go(v); @buf = [] if @buf.size == @n; unless #{PREFIX}enum_left(@f); @over = true; return @e; end; take(#{PREFIX}enum_go(@f, v)); end; " \
                            "#{failed.("raise(e) unless #{PREFIX}enum_left(@f); take(#{PREFIX}enum_fail(@f, e))")}" \
                            "def take(got); while #{PREFIX}enum_left(@f); @buf.push(#{packed}); return [@buf] if @buf.size == @n; got = #{PREFIX}enum_go(@f, nil); end; " \
                            "if @buf.empty?; @over = true; return @e; end; b = @buf; @buf = []; [b]; end; ")
      out << made.("Cons", "def initialize(f, n, e); @f = f; @n = n; @e = e; @buf = []; @over = false; end; #{kill}def #{PREFIX}go(v) = take(#{PREFIX}enum_go(@f, v)); #{again}" \
                           "def take(got); while #{PREFIX}enum_left(@f); @buf.shift if @buf.size == @n; @buf.push(#{packed}); return [@buf.dup] if @buf.size == @n; got = #{PREFIX}enum_go(@f, nil); end; @over = true; @e; end; ")
      out << made.("Cycle", "def initialize(f, n); @f = f; @n = n; @i = nil; @kept = []; @over = false; end; #{kill}" \
                            "def #{PREFIX}go(v); if @n && @n <= 0; @over = true; return nil; end; @i.nil? ? take(#{PREFIX}enum_go(@f, nil)) : again; end; #{failed.("raise(e) unless @i.nil?; take(#{PREFIX}enum_fail(@f, e))")}" \
                            "def take(got); if #{PREFIX}enum_left(@f); got = [got] if got.size > 1; @kept.push(got); return got; end; @i = 0; again; end; " \
                            "def again; if @i == 0; @n = @n - 1 if @n; if @kept.empty? || @n == 0; @over = true; return nil; end; end; got = @kept[@i]; @i = (@i + 1) % @kept.size; got; end; ")
      out << made.("List", "def initialize(xs, e); @xs = xs; @e = e; @i = 0; @over = false; end; #{failed.("raise(e)")}#{"def #{PREFIX}stop = @over = true; " if @guarded}" \
                           "def #{PREFIX}go(v); #{stop}(\"a String changed while an Enumerator walks its bytes\") if @xs.is_a?(String) && @xs != @e; " \
                           "if @i >= (@xs.is_a?(String) ? @xs.bytesize : @xs.size); @over = true; return @e; end; i = @i; @i = i + 1; [@xs.is_a?(String) ? @xs.getbyte(i) : @xs[i]]; end; ")
      fed = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, [:feed]) }
      # e の続きを作る Proc。BODY の Enumerator（と、feed を呼ぶファイルの配列）でなければ nil
      out << "def #{PREFIX}enum_source(e); #{"return -> { Enumerator#{PREFIX}List.new(e, e) } if e.is_a?(Array); " if fed}b = #{PREFIX}enum_body(e); b.nil? ? nil : b.#{PREFIX}source; end; "
      odd = "#{stop}(\"the size of an Enumerator made from an Enumerator\")"
      { with_index: ["i = nil", "Index.new(c.call, i.nil? ? 0 : i)", "i.nil? || i.is_a?(Integer)", "(i)"], each_with_index: ["", "Index.new(c.call, 0)", nil, ""],
        each_slice: ["n", "Slice.new(c.call, n, e)", "n.is_a?(Integer)", "(n)"], each_cons: ["n", "Cons.new(c.call, n, e)", "n.is_a?(Integer)", "(n)"],
        cycle: ["n = nil", "Cycle.new(c.call, n)", "n.nil? || n.is_a?(Integer)", "(n)"] }.each do |name, (param, made_by, ok, pass)|
        next unless @derived.each_key.any? { |n| n.name == name }

        # もとの size がなければ nil。あるときの each_slice などの size は写さない
        size = "from.nil? ? d.size : #{name.end_with?("with_index") ? "from.#{PREFIX}size" : "(from.#{PREFIX}size.nil? ? nil : #{odd})"}"
        native = name == :cycle ? "(n.nil? ? e.cycle : e.cycle(n))" : name == :with_index ? "(i.nil? ? e.with_index : e.with_index(i))" : "e.#{name}#{pass}"
        out << "def #{PREFIX}enum_#{name}(e#{", #{param}" unless param.empty?}); d = #{native}; #{"return d unless #{ok}; " if ok}c = #{PREFIX}enum_source(e); return d if c.nil?; from = #{PREFIX}enum_body(e); " \
               "#{BODY}.new(-> { Enumerator#{PREFIX}#{made_by} }, -> { #{size} }, from).to_enum(:each); end; "
      end
      { each_byte: "e.dup, e", each_char: "e.chars, e" }.each do |name, xs|
        next unless @derived.each_key.any? { |n| n.name == name }

        out << "def #{PREFIX}enum_#{name}(e); return e.#{name} unless e.is_a?(String); #{BODY}.new(-> { Enumerator#{PREFIX}List.new(#{xs}) }, -> { #{odd} }).to_enum(:each); end; "
      end
      out
    end

    # GeneratorPass がそのまま書き換えられるもの
    def simple_ones(all)
      n = @counter.n
      gens = all.select { |n| generator?(n) && descendants(n.block).none? { |x| x.is_a?(Prism::CallNode) && generator?(x) } }.filter_map { |n| generator(n) }
      @external = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, EXTERNAL) }
      @pushes = gens.flat_map { |g| g.pushes.flat_map { |n| n.is_a?(Prism::CallNode) && n.name == :<< ? chain(n) : [n] } }.to_h { [_1, true] }.compare_by_identity
      # 試すだけなので、使った番号を戻す（GeneratorPass が付ける名前を変えない）
      gens.select { |g| rewrite_one(g).tap { @edits.clear } }.map(&:node).tap { @counter.n = n }
    end

    # --- 1つの Enumerator.new ---

    def open_one(n)
      block = n.block
      ds = descendants(block)
      raise GiveUp if ds.any? { |x| x.is_a?(Prism::ReturnNode) || x.is_a?(Prism::RedoNode) || x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::BreakNode) && enclosing(x, Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode, Prism::LambdaNode).equal?(block)) }
      @guarded ||= ds.any? { |x| [Prism::BeginNode, Prism::RescueModifierNode].any? { |k| x.is_a?(k) } }

      y = block.parameters.parameters.requireds[0].name
      uses = ds.select { |x| variable?(x) && x.name == y && scope_of(x).equal?(block) }.map { |r| use_of(r) }.uniq { |_, u| u.__id__ }
      pushes = uses.filter_map { |k, u| u if k == :push && !discarded?(u, block) }
      @held ||= pushes.size == 1 && held?(pushes[0], block)
      raise GiveUp if pushes.any? { |u| !returned?(u, block) } && !(pushes.size == 1 && held?(pushes[0], block))

      handled(pushes) if pushes.any?

      @answers ||= !walked?(n) && collects? && uses.any? { |k, u| k == :yield && !returned?(u, block) }
      @many ||= uses.any? { |k, u| k == :yield && !(arguments(u).size == 1 && !arguments(u)[0].is_a?(Prism::SplatNode)) }
      uses.each { |k, u| @edits[u] = -> { step_text(k, u, pushes.any? { |x| x.equal?(u) }) } }
      @edits[n] = -> { "#{BODY}.new(-> { Fiber.new { ".b + (block.body ? inner(block.body) : "nil".b) + " } }, ".b + (arguments(n).empty? ? "nil".b : text(arguments(n)[0])) + ").to_enum(:each)".b }
    end

    # `y << v` の値（Yielder）が、本体の値になる配列 `[…, y << v]` の要素か。2つあると、同じ Yielder かどうかを比べられる
    def held?(u, block)
      list = @parent[u]
      list.is_a?(Prism::ArrayNode) && returned?(list, block)
    end

    # y の使い方と、書き換えるノード
    def use_of(r)
      raise GiveUp unless r.is_a?(Prism::LocalVariableReadNode)

      up = @parent[r]
      return [:pass, @parent[up]] if up.is_a?(Prism::BlockArgumentNode) && @parent[up].is_a?(Prism::CallNode) && %i[each times upto downto].include?(@parent[up].name) && @parent[up].receiver && !@parent[up].safe_navigation?
      raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.equal?(r) && !up.safe_navigation? && up.block.nil?
      raise GiveUp if arguments(up).any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      case up.name
      when :<<
        raise GiveUp unless plain_arguments?(up)

        [:push, outer_push(up)]
      when :yield then [:yield, up]
      else raise GiveUp
      end
    end

    # `y << v` の値（Yielder）が本体の値になるとき。`e.each { … }.class` は、動いて Yielder に当たれば対象外で止める
    def handled(pushes)
      return if @handled || !yielder_seen?
      messages if code.match?(MESSAGES) && @nodes.grep(Prism::RescueNode).any? { |n| (n.exceptions.empty? || n.exceptions.any? { |x| %w[NoMethodError NameError StandardError Exception].include?(x.slice) }) }
      raise GiveUp if @nodes.of(Prism::SymbolNode, Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode).any? { |n| (n.is_a?(Prism::SymbolNode) && SHOWN.include?(n.unescaped.to_sym)) || n.is_a?(Prism::CaseMatchNode) || n.is_a?(Prism::MatchPredicateNode) || n.is_a?(Prism::MatchRequiredNode) }

      @handled = true
      @nodes.each do |n|
        seen = if n.is_a?(Prism::CaseNode) then n.predicate
               elsif n.is_a?(Prism::CallNode) && n.name == :=== then arguments(n)[0]
               elsif n.is_a?(Prism::CallNode) && SHOWN.include?(n.name) && !(n.name == :class && n.receiver && classed?(n.receiver)) then n.receiver
               end
        next if seen.nil? || single_values?(seen)
        raise GiveUp if seen.is_a?(Prism::SplatNode) || (n.is_a?(Prism::CallNode) && n.safe_navigation?)

        (call = shown_class(n)) ? @edits[call] = -> { "#{PREFIX}show_class(".b + text(seen) + ")".b } : around(seen, "classed")
      end
    end

    MESSAGES = /\b(?:message|full_message|detailed_message)\b/n

    # NoMethodError のメッセージにはクラスの名前が入る。Yielder の代わりの名前が入っていたら止める
    def messages
      calls = @nodes.grep(Prism::CallNode).select { |n| %i[message full_message detailed_message].include?(n.name) }
      raise GiveUp if calls.any?(&:safe_navigation?) || calls.size != code.scan(MESSAGES).size

      @named = true
      calls.each { |n| around(n, "unnamed") }
    end

    # `p x.class` か `puts x.class` の n を表示する呼び出し
    def shown_class(n)
      call = n.is_a?(Prism::CallNode) && n.name == :class && @parent[n].is_a?(Prism::ArgumentsNode) && @parent[@parent[n]]
      return unless call.is_a?(Prism::CallNode) && %i[p puts].include?(call.name) && call.receiver.nil? && call.block.nil? && arguments(call).size == 1

      call if discarded?(call, nil) || @parent[@parent[call]].is_a?(Prism::ProgramNode)
    end

    SHOWN = %i[class is_a? kind_of? instance_of?].freeze

    # `y.yield(v)` の値は、`to_a` などで回したときは、CRuby のメソッドが中で決める値。意味論はほかの値を返すので、値を使う `y.yield` は、
    # ブロックの値をそのまま返すメソッド（ANSWERS）のブロックが答えたときだけ読む
    def answers
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && ANSWERS.include?(n.name) && n.block.is_a?(Prism::BlockNode) && !single_values?(n.receiver)

        ps = n.block.parameters
        raise GiveUp unless ps.is_a?(Prism::BlockParametersNode)

        was = @edits[ps]
        @edits[ps] = -> { (was ? instance_exec(&was) : inner(ps)) + " $#{PREFIX}answered = true;".b }
      end
    end

    # `rescue StopIteration => ex` の中の `ex.result` と、`loop { e.next }` の値。どちらも、終わった Enumerator の本体の値
    def results
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode)

        if n.name == :result && n.receiver && n.arguments.nil?
          clause = enclosing(n, Prism::RescueNode, *SCOPES)
          raise GiveUp if n.safe_navigation? || code.match?(/\braise\b[ (]*StopIteration\b/n) || defined_here?(:result)
          raise GiveUp unless clause.is_a?(Prism::RescueNode) && clause.exceptions.map { |x| x.slice } == ["StopIteration"] && clause.reference.is_a?(Prism::LocalVariableTargetNode)
          raise GiveUp unless n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name == clause.reference.name

          saved = (@saved ||= {}.compare_by_identity)[clause] ||= temp.tap do |t|
            @edits[clause.reference] = -> { "#{clause.reference.name}; #{t} = #{PREFIX}enum_ended".b }
          end
          @edits[n] = -> { "#{saved}[0]".b }
        elsif n.name == :loop && n.receiver.nil? && n.block.is_a?(Prism::BlockNode) && !discarded?(n, nil)
          raise GiveUp if descendants(n.block).any? { |x| x.is_a?(Prism::BreakNode) }

          was = @edits[n]
          @edits[n] = -> { "(".b + (was ? instance_exec(&was) : inner(n)) + "; #{PREFIX}enum_ended[0])".b }
        end
      end
    end

    def list_text(u) = arguments(u).map { |a| text(a) }.join(", ".b)

    # y に値を渡すところの文面。shown なら、`y << v` の値（Yielder）が本体の値になる
    def step_text(kind, u, shown)
      return "#{text(u.receiver)}.#{u.name}#{"(#{list_text(u)})" if u.arguments} { |#{PREFIX}x| Fiber.yield([#{PREFIX}x]) }".b if kind == :pass

      if kind == :yield
        given = "Fiber.yield([".b + list_text(u) + "])".b
        return @answers && !discarded?(u, nil) ? "#{PREFIX}answer(".b + given + ")".b : given
      end

      # `y << a << b`
      out = chain(u).map { |c| "Fiber.yield([".b + list_text(c) + "])".b }
      out << "#{HANDLE}.new".b if shown
      out.size == 1 ? out[0] : "(".b + out.join("; ".b) + ")".b
    end

    # `e.next`・`e.peek`・`e.rewind`
    def steps
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && STEPS[n.name] == arguments(n).size && n.block.nil? && n.receiver
        raise GiveUp if n.safe_navigation? || arguments(n).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

        @edits[n] = -> { "#{PREFIX}enum_#{n.name}(".b + [n.receiver, *arguments(n)].map { |x| text(x) }.join(", ".b) + ")".b }
      end
    end

    # ブロックなしの `e.map` など、もとと見分けられない Enumerator を作る呼び出しか
    def copies?(n)
      return false unless n.is_a?(Prism::CallNode) && n.receiver && !walked_now?(n)
      # 値を見るブロックを持つもの。もとの Enumerator を聞くとき（enum_body）に、そのブロックが動いてしまう
      return true if %i[chunk slice_before slice_after].include?(n.name)

      SAME.include?(n.name) && n.block.nil? && (n.arguments.nil? || %i[to_enum enum_for with_object each_with_object].include?(n.name))
    end

    LAZY_STEPS = %i[map collect select filter reject filter_map flat_map take_while drop_while take with_index uniq drop compact].freeze
    ENDS = %i[first to_a force include? find count sum reduce inject size].freeze

    # 作った Enumerator を、すぐに回し終えるか
    def walked_now?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
      return true if ENDS.include?(up.name)
      return walked_now?(up) if n.name == :lazy || (LAZY_STEPS.include?(up.name) && lazy?(n))

      up.block.is_a?(Prism::BlockNode) && !lazy?(n)
    end

    def lazy?(n) = n.is_a?(Prism::CallNode) && (n.name == :lazy || (LAZY_STEPS.include?(n.name) && lazy?(n.receiver)))

    # `e.size`。Enumerator.new の引数で決まる
    def sizes
      # each_slice・each_cons は、size がまとめる数より小さければ、その数に減らす
      if @nodes.grep(Prism::CallNode).any? { |n| open_generator?(n) && n.arguments }
        raise GiveUp if @nodes.grep(Prism::SymbolNode).any? { |n| %w[each_slice each_cons].include?(n.unescaped) }

        slices = @nodes.grep(Prism::CallNode).select { |n| %i[each_slice each_cons].include?(n.name) && n.receiver && !single_values?(n.receiver) }
        @sliced = slices.any?
        slices.each { |n| around(n.receiver, "unsized") }
      end
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :size && n.receiver && n.arguments.nil? && (@derived.key?(n.receiver) || !single_values?(n.receiver))
        # 組み込みの size はブロックを使わないが、`&式` の式は動く。自作の size は使うかもしれない
        raise GiveUp if n.safe_navigation? || n.block.is_a?(Prism::BlockArgumentNode) || (n.block && !@derived.key?(n.receiver) && method_names.include?(:size))

        @sized = true
        @edits[n] = -> { "#{PREFIX}enum_size(".b + text(n.receiver) + ")".b }
      end
    end

    # 式 n を、名前 name のメソッドに渡した値に置き換える
    def around(n, name)
      was = @edits[n]
      @edits[n] = -> { "#{PREFIX}#{name}(".b + (was ? instance_exec(&was) : inner(n)) + ")".b }
    end

    # `xs.zip(e)`。受け手が配列なら、CRuby は e の each を、配列の長さまで回す
    def zips
      @nodes.each do |n|
        raise GiveUp if n.is_a?(Prism::SymbolNode) && n.unescaped == "zip"
        next unless n.is_a?(Prism::CallNode) && n.name == :zip && n.receiver && n.arguments
        raise GiveUp if n.safe_navigation? || defined_here?(:zip) || !plain_arguments?(n)

        @zipped = true
        list = temp
        was = @edits[n.receiver]
        @edits[n.receiver] = -> { "(#{list} = ".b + (was ? instance_exec(&was) : inner(n.receiver)) + ")".b }
        arguments(n).each do |a|
          own = @edits[a]
          @edits[a] = -> { "#{PREFIX}enum_zipped(#{list}, ".b + (own ? instance_exec(&own) : inner(a)) + ")".b }
        end
      end
    end

    # next_values は、渡した値の配列のまま返す（enum_next_values）。`o.each_slice(2).lazy` の o は、いつも1つずつ渡す
    def unpacked?
      seen = code.gsub(/\.(?:next|peek)_values\b/n, "")
      seen = seen.gsub(/\.lazy\b/n, "") if @nodes.all? { |n| !n.is_a?(Prism::CallNode) || n.name != :lazy || (n.receiver && single_values?(n.receiver)) }
      seen.match?(self.class::UNPACKED)
    end

    # `y.yield(1, 2)` の2つの値は、多くのメソッドでは配列1つにまとまる。まとめないメソッド（RAW）は、ブロックの初めで元の数に戻す。
    # 意味論の Enumerator は1つずつしか渡せないので、`each` がまとめた配列を $__sr_many に覚えておき、同じ配列が来たら戻す
    def spread
      return if !@many && @nodes.grep(Prism::CallNode).none? { |n| raw_walk?(n) && rest_block?(n.block) }
      return if packs_same?

      # 戻せない形なら、2つ以上の値を渡したときに対象外で止める
      @spread = !unpacked? && @nodes.grep(Prism::LambdaNode).none? { |n| descendants(n).any? { |x| raw_walk?(x) } }
      heads = @nodes.grep(Prism::CallNode).select { |n| raw_walk?(n) }.to_h { |n| [n.block, head_of(n.block)] }.compare_by_identity
      return @spread = false if !@spread || heads.any? { |_, h| h.nil? }

      heads.each { |b, h| symbol_walk(b) if h == :symbol }
      @nodes.grep(Prism::BlockNode).each do |b|
        next unless b.parameters.is_a?(Prism::BlockParametersNode)

        head = heads.fetch(b, "$#{PREFIX}many = nil;")
        next rest_walk(b) if head == :rest

        was = @edits[b.parameters]
        @edits[b.parameters] = -> { (was ? instance_exec(&was) : inner(b.parameters)) + " #{head}".b }
      end
    end

    # 続き f を動かす文面。Fiber のほかに SOURCES もありうるときは、どちらかを見て呼び分ける
    def fiber(what, arg = nil)
      return "#{PREFIX}enum_#{what}(f#{", #{arg}" if arg})" if @derived.any?

      { "go" => arg == "nil" ? "f.resume" : "f.resume(#{arg})", "left" => "f.alive?", "stop" => "f.kill", "fail" => "f.raise(#{arg})" }[what]
    end

    def walk
      turn = "yield(#{PREFIX}give(got))"
      turn = "(before = $#{PREFIX}answered; $#{PREFIX}answered = false; v = #{turn}; known = $#{PREFIX}answered; $#{PREFIX}answered = before; $#{PREFIX}known = known; v)" if @answers
      return format(GUARDED, turn: turn, fail: fiber("fail", "err"), go: fiber("go", "v"), left: fiber("left"), stop: fiber("stop")) if @guarded

      turn = "while #{fiber("left")}; got = #{fiber("go", turn)}; end; "
      @spread ? "begin; #{turn}ensure; $#{PREFIX}many = nil; end; " : turn
    end

    def symbol_block?(b) = b.is_a?(Prism::BlockArgumentNode) && b.expression.is_a?(Prism::SymbolNode) && b.expression.unescaped.match?(/\A[a-z_]\w*[?!]?\z/) && @parent[b].receiver && !@parent[b].safe_navigation?

    # 受け手が1つずつ渡すかを確かめる関数。Hash の select・to_h などは、キーと値の2つを渡す
    def by_ones(call) = ProcPass::HASH_TWO.include?(call.name) ? "single_values" : "one_by_one"

    # `o.map(&:f)`。2つ以上の値を渡されると、CRuby は2つ目からを f の引数にする
    def symbol_walk(b)
      call = @parent[b]
      f = b.expression.unescaped
      one = temp
      @singled = true
      receiver = @edits[call.receiver]
      @edits[call] = -> do
        "#{PREFIX}#{by_ones(call)}(".b + (receiver ? instance_exec(&receiver) : inner(call.receiver)) + ").#{call.name}#{"(#{list_text(call)})" if call.arguments} { |#{one}| #{one} = #{PREFIX}given_all(#{one}); " \
          "#{one}.size == 1 ? #{one}[0].#{f} : (#{one}.size == 2 ? #{one}[0].#{f}(#{one}[1]) : #{PREFIX}out_of_model(\"a Symbol block that takes this number of values\")) }".b
      end
    end

    def rest_block?(b) = b.is_a?(Prism::BlockNode) && b.parameters.is_a?(Prism::BlockParametersNode) && b.parameters.parameters&.rest.is_a?(Prism::RestParameterNode)

    # `o.map { |*r| … }`・`{ |a, *r| … }`。o が1つずつ渡すものだとわかれば、`|x|` で受けて元の数の配列にする
    def rest_walk(b)
      call = @parent[b]
      ps = b.parameters.parameters
      one = temp
      @singled = true
      around(call.receiver, by_ones(call))
      @edits[b.parameters] = -> { "|#{one}| #{one} = #{PREFIX}given_all(#{one}); #{"#{one} = #{one}[0] if #{one}.size == 1 && #{one}[0].is_a?(Array); " if ps.requireds.any?}" \
                                "#{ps.requireds.each_with_index.map { |x, i| "#{x.name} = #{one}[#{i}]; " }.join}#{ps.rest.name} = #{one}.drop(#{ps.requireds.size});".b }
    end

    def raw_walk?(n) = n.is_a?(Prism::CallNode) && RAW.include?(n.name) && n.block && !single_values?(n.receiver)

    # ブロック b の初めに足して、まとめた配列を元の数に戻す文。足さなくてよければ ""、戻せなければ nil
    def head_of(b)
      return symbol_block?(b) ? :symbol : nil unless b.is_a?(Prism::BlockNode)
      return "$#{PREFIX}many = nil;" if b.parameters.nil?
      return nil unless b.parameters.is_a?(Prism::BlockParametersNode) && (ps = b.parameters.parameters)

      all = ps.compact_child_nodes
      return nil if ps.keywords.any? || ps.keyword_rest || ps.block
      return @parent[b].receiver && !@parent[b].safe_navigation? && b.parameters.locals.empty? && all.all? { |x| x.is_a?(Prism::RequiredParameterNode) || (x.is_a?(Prism::RestParameterNode) && x.name) } && ps.posts.empty? ? :rest : nil if rest_block?(b)
      # 引数が2つ以上なら、Ruby が配列を分ける
      return "$#{PREFIX}many = nil;" if all.size >= 2 && ps.requireds.size + ps.posts.size >= 1

      case all
      in [Prism::RequiredParameterNode => a] then "#{a.name} = #{PREFIX}given_one(#{a.name});"
      else nil
      end
    end

    def give_definitions
      out = "$#{PREFIX}many = nil; def #{PREFIX}give(got); $#{PREFIX}many = nil; return got[0] if got.size == 1; "
      return out + "#{PREFIX}out_of_model(\"an Enumerator that passes several values at once\"); end; " if @many && @spread == false

      out << "$#{PREFIX}many = got; " if @spread
      out << "got.empty? ? nil : got; end; "
      return out unless @spread

      out << "def #{PREFIX}given_one(a); m = $#{PREFIX}many; $#{PREFIX}many = nil; !m.nil? && a.equal?(m) ? a[0] : a; end; " \
             "def #{PREFIX}given_all(x); m = $#{PREFIX}many; $#{PREFIX}many = nil; return [x] if m.nil?; return x.nil? ? [] : [x] if m.empty?; x.equal?(m) ? m.dup : [x]; end; "
    end

    def definitions
      stop = ->(why) { "#{PREFIX}out_of_model(\"#{why}\")" }
      asked = @derived.any? || @stepped || @zipped || @singled || @sized || @sliced
      ask = asked ? "if $#{PREFIX}asking; yield(self); return nil; end; " : ""
      out = +"class #{HANDLE}; def __sr_library = nil; def inspect = #{stop["an Enumerator::Yielder shown as a String"]}; def to_s = inspect; #{"def <<(v) = #{stop["an Enumerator::Yielder called after its block"]}; " if @held}end; "
      out << "class #{BODY}; def __sr_library = nil; def initialize(c, size#{", from = nil" if @derived.any?}); @c = c; @size = size; @over = false; #{"@from = from; " if @derived.any?}end; " \
             "def each; #{ask}f = @c.call; got = #{fiber("go", "nil")}; #{walk}got; end; "
      out << "def #{PREFIX}size = @size.is_a?(Proc) ? @size.call : @size; " if @sized || @sliced || @derived.any?
      out << "def #{PREFIX}source = @c; " if @derived.any?
      if @stepped
        out << "def #{PREFIX}step(keep); if @held.nil?; finish if @over; " \
               "f = @cursor || @c.call; #{"$#{PREFIX}known = true; " if @answers}v = nil; unless @cursor.nil?; v = @fed; @fed = nil; end; @cursor = nil; got = #{fiber("go", "v ? v[0] : nil")}; " \
               "if #{fiber("left")}; @cursor = f; @held = got; else; @over = true; @fed = nil; @last = got; finish; end; end; " \
               "v = @held; @held = nil unless keep; v; end; def finish; $#{PREFIX}ended = [@last]; raise(StopIteration, \"iteration reached an end\"); end; def #{PREFIX}feed(v); raise(TypeError, \"feed value already set\") if @fed; @fed = [v]; nil; end; def #{PREFIX}rewind; #{"@from.#{PREFIX}rewind if @from; " if @derived.any?}@over = false; @fed = nil; @held = nil; @cursor = nil; end; "
      end
      out << "end; " << give_definitions
      out << "def #{PREFIX}classed(x) = x.is_a?(#{HANDLE}) ? #{stop["the class Enumerator::Yielder"]} : x; def #{PREFIX}show_class(x) = x.is_a?(#{HANDLE}) ? puts(\"Enumerator::Yielder\") : p(x.class); " if @handled
      out << "def #{PREFIX}unnamed(x) = x.is_a?(String) && x.include?(\"#{HANDLE}\") ? #{stop["the name of Enumerator::Yielder in a message"]} : x; " if @named
      out << "$#{PREFIX}answered = false; $#{PREFIX}known = false; def #{PREFIX}answer(v) = $#{PREFIX}known ? v : #{stop["the value of Enumerator::Yielder#yield in this method"]}; " if @answers
      return out unless asked

      out << "$#{PREFIX}asking = false; "
      # e が BODY の Enumerator なら、その BODY。each_with_index などをはさんでいれば、対象外で止める
      out << "def #{PREFIX}enum_body(e); return nil unless e.is_a?(Enumerator); r = nil; s = nil; $#{PREFIX}asking = true; " \
             "begin; e.each { |x| r = x; break; }; e.each { |x, y| s = y; break; }; ensure; $#{PREFIX}asking = false; end; return r if r.is_a?(#{BODY}) && s.nil?; " \
             "#{stop["next of an Enumerator made from an Enumerator"]} if r.is_a?(#{BODY}) || (r.is_a?(Array) && r.flatten.any? { |x| x.is_a?(#{BODY}) }); nil; end; "
      if @zipped
        out << "def #{PREFIX}enum_zipped(xs, e); return e unless e.is_a?(Enumerator); b = #{PREFIX}enum_body(e); return e if b.nil?; #{stop["zip of a value other than an Array with an Enumerator"]} unless xs.is_a?(Array); e.first(xs.size); end; "
      end
      if @singled
        out << "def #{PREFIX}one_by_one(o); return o if o.is_a?(Array) || o.is_a?(Hash) || o.is_a?(Range) || (o.is_a?(Enumerator) && !#{PREFIX}enum_body(o).nil?); #{stop["a block with *r whose number of values is not known"]}; end; "
        if @nodes.grep(Prism::CallNode).any? { |n| n.block && by_ones(n) == "single_values" }
          out << "def #{PREFIX}single_values(o); #{stop["a Hash method that gives two values to a block with *r"]} if o.is_a?(Hash); #{PREFIX}one_by_one(o); end; "
        end
      end
      out << "def #{PREFIX}enum_size(e); return e.size unless e.is_a?(Enumerator); b = #{PREFIX}enum_body(e); b.nil? ? e.size : b.#{PREFIX}size; end; " if @sized
      out << "def #{PREFIX}unsized(e); return e unless e.is_a?(Enumerator); b = #{PREFIX}enum_body(e); #{stop["each_slice of an Enumerator with a size"]} unless b.nil? || b.#{PREFIX}size.nil?; e; end; " if @sliced
      out << sources if @derived.any?
      return out unless @stepped

      out << "def #{PREFIX}unstepped(e) = e.is_a?(Enumerator) && !#{PREFIX}enum_body(e).nil? ? #{stop["an Enumerator made from an Enumerator without a block"]} : e; "
      out << "def #{PREFIX}enum_feed(e, v); b = #{PREFIX}enum_body(e); #{stop["Enumerator#feed"]} if b.nil?; b.#{PREFIX}feed(v); end; " if @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, [:feed]) }
      out << "$#{PREFIX}ended = nil; def #{PREFIX}enum_ended = $#{PREFIX}ended.nil? ? #{stop["the result of an Enumerator that is not known"]} : $#{PREFIX}ended; "
      # peek の値を書き換えても、次の next の値は変わらない
      { next: false, peek: true }.each do |name, keep|
        out << "def #{PREFIX}enum_#{name}(e); b = #{PREFIX}enum_body(e); if b.nil?; $#{PREFIX}ended = nil; return e.#{name}; end; got = b.#{PREFIX}step(#{keep}); got.size > 1 ? got#{".dup" if keep} : got[0]; end; "
        next if @nodes.of(Prism::CallNode, Prism::SymbolNode).none? { |n| names?(n, [:"#{name}_values"]) }

        out << "def #{PREFIX}enum_#{name}_values(e); b = #{PREFIX}enum_body(e); #{stop["#{name}_values of an Enumerator"]} if b.nil?; b.#{PREFIX}step(#{keep})#{".dup" if keep}; end; "
      end
      out << "def #{PREFIX}enum_rewind(e); b = #{PREFIX}enum_body(e); return e.rewind if b.nil?; b.#{PREFIX}rewind; e; end; "
      out
    end
  end
end
