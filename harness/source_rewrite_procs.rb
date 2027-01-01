# frozen_string_literal: true

require_relative "source_rewrite_splat"

# ブロック・proc・lambda の、必須でない引数（docs/decisions/2026-12-24-proc-parameters.md。キーワード引数は 2026-12-24-proc-keywords.md、受け手がわからない形は 2026-12-27-argument-forms.md）。
#
# 意味論のブロックと Proc の引数は、名前の並びだけ。必須でない引数・`*r`・`&b`・分解する引数を持つものを、名前だけの引数と、
# 本体の先頭の代入に直す。値がいくつ渡るかで代入が決まるので、渡す側（`yield`・`f.call`・組み込みのメソッド）を文面からたどる。
module SourceRewrite
  # ローカル変数がどのスコープのものかを調べ、名前を変える
  module Scopes
    HARD = [Prism::DefNode, Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].freeze
    SCOPES = [*HARD, Prism::BlockNode, Prism::LambdaNode].freeze
    VARIABLES = [Prism::LocalVariableReadNode, Prism::LocalVariableWriteNode, Prism::LocalVariableTargetNode, Prism::LocalVariableOperatorWriteNode,
                 Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode].freeze
    KEYWORDS = [Prism::RequiredKeywordParameterNode, Prism::OptionalKeywordParameterNode, Prism::KeywordRestParameterNode].freeze
    PARAMETERS = [Prism::RequiredParameterNode, Prism::OptionalParameterNode, Prism::RestParameterNode, Prism::BlockParameterNode, Prism::BlockLocalVariableNode, *KEYWORDS].freeze

    private

    # `yield 1` を、受け取った Proc の変数 name の呼び出しにした文面
    def yield_text(n, name)
      as = n.arguments&.arguments || []
      call = "#{name}.call(#{as.empty? ? "" : render(as[0].location.start_offset, n.arguments.location.end_offset, as)})"
      return call if guarded?(n, name)

      # ブロックがないときも、引数は先に評価する
      keywords = as.last.is_a?(Prism::KeywordHashNode) ? as.last.elements : []
      still = (as.grep_v(Prism::KeywordHashNode) + keywords.flat_map { |e| e.is_a?(Prism::AssocNode) ? [e.key, e.value.is_a?(Prism::ImplicitNode) ? e.value.value : e.value] : [e.value] }).all? { |a| a && read_only?(a) }
      shown = as.map { |a| a.is_a?(Prism::KeywordHashNode) && splat_hash?(a.elements) ? hash_text(a.elements) : text(a) }
      asked = method_names.include?(:nil?) ? "!#{name}" : "#{name}.nil?"
      "(#{asked} ? #{"([#{shown.join(", ")}]; " unless still}raise(LocalJumpError, \"no block given (yield)\")#{")" unless still} : #{call})"
    end

    # `yield if block_given?`・`if b … yield … end` の中か
    def guarded?(n, name)
      up = @parent[n]
      until up.nil? || up.is_a?(Prism::DefNode)
        return true if up.is_a?(Prism::IfNode) && up.statements && up.statements.location.start_offset <= n.location.start_offset && n.location.end_offset <= up.statements.location.end_offset &&
                       (up.predicate.slice == "block_given?" || up.predicate.slice.b == name.b)

        up = @parent[up]
      end
      false
    end

    def scope_of(n)
      s = enclosing(n, *SCOPES)
      n.depth.times { s = enclosing(s, *SCOPES) } if n.respond_to?(:depth)
      s
    end

    # スコープごと、名前ごとの、変数を書いたノード
    def variables
      @variables ||= @nodes.each_with_object({}.compare_by_identity) do |n, out|
        next unless (VARIABLES + PARAMETERS).any? { n.is_a?(_1) } && n.name

        ((out[scope_of(n)] ||= {})[n.name] ||= []) << n
      end
    end

    # ブロック b の外側に、name という変数が見えるか
    def visible_outside?(b, name)
      s = b
      until HARD.any? { s.is_a?(_1) }
        s = enclosing(s, *SCOPES)
        return true if s.locals.include?(name)
      end
      false
    end

    # b の変数 name を、ほかにない名前に変える
    def rename(b, name)
      (@renamed ||= {})[[b.__id__, name]] ||= begin
        ns = variables[b][name]
        # キーワード引数の名前は、呼び出しに見える。引数の並びから外して、本体の変数だけに別の名前をつける
        ns = ns.reject { |n| KEYWORDS.any? { n.is_a?(_1) } }
        raise GiveUp if ns.any? { |n| @parent[n].is_a?(Prism::MatchWriteNode) || @edits[n] }

        new = temp
        ns.each do |n|
          if @parent[n].is_a?(Prism::ImplicitNode)
            # `{k:}`・`f(k:)`
            raise GiveUp if @edits[pair = @parent[@parent[n]]]

            @edits[n] = -> { new }
            next @edits[pair] = -> { pair_text(pair) }
          end
          at = n.is_a?(Prism::RestParameterNode) || n.is_a?(Prism::BlockParameterNode) ? n.name_loc.start_offset : n.location.start_offset
          @edits[n] = -> { @src.byteslice(n.location.start_offset, at - n.location.start_offset) + new.b + render(at + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes) }
        end
        new
      end
    end

    # ブロックか lambda の文面。list は引数、pre は本体の前に置く文（文面か、文面を作る手続き）
    def literal_text(n, list, pre)
      from = n.is_a?(Prism::BlockNode) && n.parameters ? n.parameters.location.end_offset : n.opening_loc.end_offset
      gap = "\n" * @src.byteslice(n.location.start_offset, from - n.location.start_offset).count("\n")
      body = render(from, n.closing_loc.start_offset, [n.body].compact)
      body = " begin#{body} end ".b if n.body.is_a?(Prism::BeginNode) && !pre.empty?
      lines = pre.map { |s| " #{s.is_a?(Proc) ? instance_exec(&s) : s};".b }
      lines << " nil;" if n.body.nil? && !pre.empty?
      head = n.is_a?(Prism::LambdaNode) ? "->(#{list.join(", ")}) #{n.opening}" : "#{n.opening}#{" |#{list.join(", ")}|" unless list.empty?}"
      "#{head.b}#{gap}#{lines.join}".b + (body.start_with?(" ", "\n") || body.empty? ? "" : " ") + body + n.closing.b
    end

    # n の文面の、at の位置に add を足したもの
    def inserted(n, at, add)
      render(n.location.start_offset, at, n.compact_child_nodes) + add.b + render(at, n.location.end_offset, n.compact_child_nodes)
    end

    PROC_MAKERS = %i[proc lambda].freeze

    # `proc { }`・`lambda { }`・`Proc.new { }`
    def proc_maker?(c)
      c.is_a?(Prism::CallNode) && c.block.is_a?(Prism::BlockNode) && c.arguments.nil? &&
        ((PROC_MAKERS.include?(c.name) && c.receiver.nil?) || (c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Proc))
    end

    def unwrap(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
      e
    end

    # このブロックから抜ける break・やり直す redo（kinds）。中のブロックやループの中のものは数えない
    def jumps?(n, *kinds)
      return false if n.nil?
      return true if kinds.any? { n.is_a?(_1) }
      return false if [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { n.is_a?(_1) }

      n.compact_child_nodes.any? { jumps?(_1, *kinds) }
    end

    # 中のブロックからも抜ける return
    def returns?(n)
      return true if n.is_a?(Prism::ReturnNode)
      return false if n.nil? || n.is_a?(Prism::LambdaNode) || n.is_a?(Prism::DefNode)

      n.compact_child_nodes.any? { returns?(_1) }
    end
  end

  # `&b` を受け取るメソッドの `yield x` を `b.call(x)` に、`block_given?` を `!b.nil?` にする。proc の中の `yield` は、メソッドに `&b` を足して同じにする
  class YieldCallPass < Pass
    include Scopes

    private

    def plan
      return if code.match?(/(?<!@)\b(?:parameters|binding|local_variables)\b/n) || code.match?(/\b(?:def|alias|alias_method) +:?(?:self\.)?block_given\?|:block_given\?/n)

      owned = @nodes.of(Prism::YieldNode, Prism::CallNode).select { |n| n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && n.name == :block_given? && n.receiver.nil?) }.group_by { enclosing(_1, Prism::DefNode) }
      owned = owned.reject { |d, _| d.nil? }.to_a
      blk = @nodes.grep(Prism::DefNode).select { |d| d.parameters&.block }.to_h { [_1.name, true] }
      # yield するだけのメソッドは、意味論では Proc の変数を `&f` で受け取れない
      passed = @nodes.grep(Prism::CallNode).select { |n| n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression }.group_by(&:name)
      passed.select! { |name, cs| !BUILTIN[name] && cs.none? { |c| c.block.expression.is_a?(Prism::SymbolNode) } }
      @forced = owned.map(&:first).select { |d| !blk[d.name] && passed.key?(d.name) }.to_h { [_1.name, true] }
      blk.merge!(@forced)
      # `&b` を足すと、そのメソッドに渡すブロックは Proc になる
      loop do
        added = owned.reject { |d, ns| blk[d.name] || ns.none? { |n| in_proc?(n, d, blk) } }
        break if added.empty?

        added.each { |d, _| blk[d.name] = true }
      end
      owned.each do |d, ns|
        b = d.parameters&.block
        next unless b ? b.name : @forced[d.name] || ns.any? { |n| in_proc?(n, d, blk) }

        convert(d, ns, b)
      end
    end

    def in_proc?(n, d, blk)
      until n.equal?(d)
        return true if n.is_a?(Prism::LambdaNode)

        up = @parent[n]
        return true if n.is_a?(Prism::BlockNode) && (proc_maker?(up) || (up.is_a?(Prism::CallNode) && blk[up.name]))

        n = up
      end
      false
    end

    def convert(d, ns, b)
      return if d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode) || ns.any? { |n| heredocs_in?(n) || (d.parameters && n.location.start_offset < d.parameters.location.end_offset) || enclosing(n, Prism::SingletonClassNode, Prism::ClassNode, Prism::DefNode) != d }
      if b
        # 代入し直した b は、渡されたブロックではないので、はじめに別の変数に入れておく
        return keep_block(d, ns, b) if variables[d][b.name].any? { |n| !n.is_a?(Prism::LocalVariableReadNode) && !n.equal?(b) }
        return if descendants(d).any? { |n| (n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode)) && n.locals.include?(b.name) }
      else
        name = temp
        p = d.parameters
        at, add = p ? [p.location.end_offset, ", &#{name}"] : d.rparen_loc ? [d.rparen_loc.start_offset, "&#{name}"] : [d.name_loc.end_offset, "(&#{name})"]
        @edits[d] = -> { inserted(d, at, add) }
      end
      ask(ns, name || b.name.to_s)
    end

    def keep_block(d, ns, b)
      return if heredocs_in?(d)

      name = temp
      ps = d.parameters
      list = (ps.requireds + ps.optionals + [ps.rest] + ps.posts + ps.keywords + [ps.keyword_rest, b]).compact
      @edits[d] = -> { rebuilt_def(d, list.sort_by { _1.location.start_offset }.map { text(_1) }, ["#{name} = #{b.name}"]) }
      ask(ns, name)
    end

    def ask(ns, name)
      ns.each { |n| @edits[n] = n.is_a?(Prism::YieldNode) ? -> { yield_text(n, name) } : -> { block_set_text(name) } }
    end
  end

  # ブロックの中だけの変数（`{ |x; y| … }`）に別の名前をつけ、`xs.map(&proc { |x| … })` をブロックに直す
  class BlockLocalPass < Pass
    include Scopes

    private

    def plan
      return if code.match?(/\b(?:binding|local_variables)\b/n)

      @nodes.of(Prism::BlockNode, Prism::LambdaNode, Prism::CallNode, Prism::SuperNode).each do |n|
        case n
        when Prism::BlockNode, Prism::LambdaNode then block_locals(n)
        when Prism::CallNode, Prism::SuperNode then literal_block(n)
        end
      end
    end

    def block_locals(n)
      ps = n.parameters
      return unless ps.is_a?(Prism::BlockParametersNode) && !ps.locals.empty? && !jumps?(n.body, Prism::RedoNode)

      names = ps.locals.map { |v| rename(n, v.name) }
      list = ps.parameters
      @edits[n] = -> { literal_text(n, list ? [text(list)] : [], names.map { "#{_1} = nil" }) }
    rescue GiveUp
      nil
    end

    # `f(x, &proc { … })` と `f(x, &->(y) { … })`。proc の break、lambda の break・return は、行き先が変わる
    def literal_block(c)
      return unless c.block.is_a?(Prism::BlockArgumentNode) && (c.is_a?(Prism::SuperNode) ? c.lparen_loc : c.opening == "(") && !%i[proc lambda define_method define_singleton_method].include?(c.is_a?(Prism::CallNode) ? c.name : nil)

      e = unwrap(c.block.expression)
      made = proc_maker?(e)
      lam = e.is_a?(Prism::LambdaNode) || (made && e.name == :lambda)
      b = made ? e.block : e
      return unless (made || lam) && !jumps?(b.body, Prism::BreakNode, Prism::RedoNode) && !heredocs_in?(c)

      if lam
        ps = b.parameters
        return unless c.is_a?(Prism::CallNode) && BlockPass::ONE.include?(c.name) && @nodes.grep(Prism::DefNode).none? { |d| d.name == c.name } && !returns?(b.body)
        return unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && ps.parameters && ps.parameters.requireds.size == 1 && ps.parameters.compact_child_nodes.size == 1
        # each_with_index などの続きは、値を2つ渡す
        return if (r = unwrap(c.receiver)).is_a?(Prism::CallNode) && r.block.nil? && r.name.match?(/with_/)
      end
      as = c.arguments&.arguments || []
      @edits[c] = lambda do
        args = as.empty? ? "" : "(#{render(as[0].location.start_offset, c.arguments.location.end_offset, as)})"
        from = c.is_a?(Prism::SuperNode) ? c.lparen_loc.start_offset : c.opening_loc.start_offset
        head = render(c.location.start_offset, from, [c.is_a?(Prism::CallNode) ? c.receiver : nil].compact)
        args = "()" if c.is_a?(Prism::SuperNode) && args.empty?
        params = b.parameters ? (b.is_a?(Prism::LambdaNode) ? [text(b.parameters).delete_prefix("(").delete_suffix(")")] : [render(b.parameters.opening_loc.end_offset, b.parameters.closing_loc.start_offset, [b.parameters])]) : []
        "#{head}#{args} ".b + block_text(b, params)
      end
    end

    def block_text(b, params)
      t = literal_text(b, params, [])
      b.is_a?(Prism::LambdaNode) ? "#{b.opening}#{" |#{params[0]}|" unless params.empty?}".b + t.byteslice((t.index(b.opening.b, 4 + (params[0] || "").bytesize) + b.opening.bytesize)..) : t
    end
  end

  # 必須でない引数を持つブロック・proc・lambda。
  #
  # Proc の値が文面のどこを通るかをたどって、同じ Proc が届きうる変数・引数を1つの集まり（Flow）にし、値を渡すところ（Site）を集める。
  # - どこも同じ数の値を渡すなら、渡す側はそのままにして、ブロックの引数だけをその数に合わせる
  # - 数がまちまちで、渡す側が全部文面に見えるなら、値を1つの配列で渡すことにして、両側を書き換える
  # - キーワードを渡すところがあり、受け取るか `**h` で渡すものがあるなら、キーワードを1つの Hash にして、値の後ろの引数で渡す
  # Proc が文面から見えないところへ行くなら、何もしない
  class ProcPass < Pass
    include Prelude

    include Scopes

    # lits: 届く Proc、sites: 値を渡すところ、infos: arity などを聞くところ、
    # lost: 文面に見えないところで呼ばれうる、open: 文面に見えない値が入りうる
    Flow = Struct.new(:up, :lits, :sites, :infos, :lost, :open)
    # args は位置で渡す値、keywords は渡すキーワード（`k: v` と `**h` の並び。なければ nil）、n は args の数（数が決まらなければ nil）、
    # kind は :call・:yield・:exec（キーワードか `*xs` を渡す instance_exec）・:core（組み込みのメソッド）・:hash（受け手が Hash なら2つ、ほかは1つ）
    Site = Struct.new(:kind, :node, :args, :n, :keywords) do
      # 組が1つはある
      def surely_keyed? = keywords.elements.any?(Prism::AssocNode)
    end
    # value: ブロックでなく Proc になる
    Literal = Struct.new(:node, :lambda, :value) do
      def shape = node.parameters.is_a?(Prism::BlockParametersNode) ? node.parameters.parameters : nil

      # キーワードを受け取るか、`**nil` で断る
      def keyed? = !shape.nil? && (!shape.keywords.empty? || !shape.keyword_rest.nil?)
      def refuses_keywords? = !shape.nil? && shape.keyword_rest.is_a?(Prism::NoKeywordsParameterNode)
      def required_keywords = shape.nil? ? [] : shape.keywords.grep(Prism::RequiredKeywordParameterNode).map(&:name)
    end

    CALLS = %i[call () yield [] ===].freeze
    INFOS = %i[arity lambda? parameters].freeze
    METHOD_VALUES = %i[method public_method singleton_method instance_method public_instance_method].freeze
    # 組み込みのメソッドが、ブロックに渡す値の数
    HASH_TWO = %i[select filter reject select! filter! reject! keep_if delete_if to_h].freeze
    COUNTS = { 0 => %i[loop],
               1 => (BlockPass::ONE + HASH_TWO + %i[find_all each_slice each_cons each_pair combination permutation repeated_combination repeated_permutation product fill zip cycle minmax_by
                                                    transform_values! transform_keys! uniq! each_grapheme_cluster each_codepoint sub gsub sub! gsub! fetch fetch_values delete then yield_self tap
                                                    bsearch to_set catch rindex]).uniq,
               2 => %i[each_with_index each_with_object with_index with_object inject reduce sort sort! min max minmax chunk_while slice_when],
               3 => %i[merge merge! update] }.flat_map { |n, ms| ms.map { [_1, n] } }.to_h.freeze
    # `each_with_index.map { … }` のように、2つ組を2つの値のまま渡すもの（ほかは [値, 番号] を1つ渡す）
    SPREAD = %i[each map collect flat_map collect_concat filter_map count find_index any? all? none? one? take_while to_h uniq].freeze
    PAIRS = %i[each_with_index with_index each_with_object with_object].freeze
    # 受け手が2つの値を渡しても、[a, b] にまとめてからブロックに渡すもの
    PACKED = (PAIRS + %i[inject reduce each_slice each_cons]).freeze
    MAKERS = (PAIRS + %i[each map collect flat_map select filter reject times upto downto step each_char each_byte each_slice each_cons each_index each_key each_value each_pair each_entry
                         reverse_each cycle find_index group_by partition sort_by min_by max_by filter_map
                         select! filter! reject! keep_if delete_if]).freeze
    ARRAYS = %i[to_a map collect flat_map sort sort_by chars bytes keys values split reverse zip each_slice each_cons combination permutation product lines partition].freeze
    HASHES = %i[to_h group_by tally].freeze

    COUNTED = "#{PREFIX}counted"
    COUNTED_CLASSES = %w[Array Hash Range String Numeric Struct NilClass].freeze

    private

    def plan
      @literals = @nodes.of(Prism::BlockNode, Prism::LambdaNode).select { |n| n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode) }
      handed = @nodes.grep(Prism::CallNode).select { |n| n.block.is_a?(Prism::BlockArgumentNode) && fixed_proc(n.block.expression) }
      keyed = @nodes.of(Prism::YieldNode, Prism::CallNode).any? { |n| (n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && CALLS.include?(n.name))) && n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) }
      return if (@literals.none? { |n| complex?(n) } && handed.empty? && !keyed) || helpers_redefined? || own_to_a? || code.match?(/\b(?:binding|local_variables|to_ary|instance_variable_get|refine)\b/n)

      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      @flows = {}
      @assigned = @nodes.grep(Prism::ConstantWriteNode).to_h { [_1.name, true] }
      @unsure = {}
      guards = []
      follow
      @flows.values.map { root(_1) }.uniq(&:__id__).each do |f|
        given = f.sites.any?(&:keywords)
        next unless given || f.lits.any? { needy?(_1) }

        saved = @edits.dup
        begin
          f.lost || f.lits.empty? ? hash_arguments(f) : rewrite(f)
          guards.concat(f.sites.filter_map { |s| s.node.receiver if %i[core hash].include?(s.kind) && @unsure[s.node] })
        rescue GiveUp
          @edits = saved
          @renamed = nil
        end
      end
      handed.each { |c| hand_over(c) }
      guard(guards.uniq(&:__id__))
    end

    # 受け手 rs が、ブロックに渡す値の数が文面と違いうるもの（Enumerator と、自作の each を持つ Enumerable）なら、動かすときに対象外で止める
    def guard(rs)
      return if rs.empty?

      rs.each do |r|
        was = @edits[r]
        @edits[r] = -> { "#{COUNTED}(#{was ? instance_exec(&was) : inner(r)})" }
      end
      prepend_definitions { "def #{COUNTED}(x); return(x) if #{COUNTED_CLASSES.map { "x.is_a?(#{_1})" }.join(" || ")}; #{PREFIX}out_of_model(\"optional block parameters on an Enumerator or an Enumerable object\"); end; " }
    end

    # e が、1度だけ `f = proc { … }` と代入した変数なら、その Proc のブロック
    def fixed_proc(e)
      return nil unless e.is_a?(Prism::LocalVariableReadNode)

      ns = variables[scope_of(e)][e.name].grep_v(Prism::LocalVariableReadNode)
      w = ns[0]
      return nil unless ns.size == 1 && w.is_a?(Prism::LocalVariableWriteNode) && w.location.start_offset < e.location.start_offset && @parent[@parent[w]].equal?(scope_of(w))

      v = unwrap(w.value)
      v.is_a?(Prism::LambdaNode) ? Literal.new(v, true, true) : proc_maker?(v) ? Literal.new(v.block, v.name == :lambda, true) : nil
    end

    # 組み込みのメソッドに渡す `xs.map(&f)` は、`xs.map { |x| f.call(x) }`。意味論は、Proc を渡せる組み込みのメソッドが限られる
    def hand_over(c)
      return if @edits[c] || c.name == :instance_exec || c.receiver.nil? || heredocs_in?(c) || @defs.key?(c.name) || c.opening != "("

      l = fixed_proc(c.block.expression)
      n = core_count(c)
      return unless n.is_a?(Integer) && !@unsure[c] && !jumps?(l.node.body, Prism::BreakNode)
      # lambda は引数の数を調べ、値が2つ組のときの扱いがメソッドで違う
      return if l.lambda && !(l.shape && l.shape.requireds.size == n && l.shape.compact_child_nodes.all?(Prism::RequiredParameterNode))

      xs = Array.new(n) { temp }
      @edits[c] = -> { handed_text(c, xs, xs.join(", ")) }
    end

    def complex?(n)
      p = n.parameters.is_a?(Prism::BlockParametersNode) ? n.parameters.parameters : nil
      !p.nil? && !(p.compact_child_nodes.all?(Prism::RequiredParameterNode))
    end

    # 意味論（harness/ast.rb）がそのままでは読まない引数か
    def needy?(l)
      p = l.shape or return false
      return false if p.compact_child_nodes == [p.rest] && p.rest.is_a?(Prism::RestParameterNode) && p.rest.name == MANY.to_sym
      return true unless p.compact_child_nodes.all? { |x| x.is_a?(Prism::RequiredParameterNode) || x.is_a?(Prism::MultiTargetNode) }

      p.requireds.grep(Prism::MultiTargetNode).any? { |m| l.value || m.rest || !m.rights.empty? || m.lefts.any?(Prism::MultiTargetNode) }
    end

    # --- 値の通り道 ---

    def flow(*key) = root(@flows[key] ||= Flow.new(nil, [], [], [], false, false))

    def root(f)
      f = f.up while f.up
      f
    end

    def join(a, b)
      a, b = root(a), root(b)
      return if a.equal?(b)

      b.up = a
      a.lits.concat(b.lits)
      a.sites.concat(b.sites)
      a.infos.concat(b.infos)
      a.lost ||= b.lost
      a.open ||= b.open
    end

    def follow
      @valued = valued_methods
      @odd_receivers = odd_receivers?
      @defs.each_value do |ds|
        ds.each do |d|
          odd = @valued.nil? || @valued.include?(d.name)
          f = blk_flow(d)
          values = [d.body.is_a?(Prism::StatementsNode) ? d.body.body.last : d.body, *descendants(d).grep(Prism::ReturnNode).map { |x| x.arguments&.arguments&.first }]
          flow(:return, d.__id__).open = true unless values.compact.all? { known?(_1) }
          f.open = true if odd || (BUILTIN[d.name] && d.name != :initialize && !only_called_here?(d))
          # super と `g(...)` はブロックをそのまま渡す
          f.lost = true if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || x.is_a?(Prism::ForwardingArgumentsNode) }
          (d.parameters&.compact_child_nodes || []).each do |p|
            next if p.is_a?(Prism::BlockParameterNode) || !p.respond_to?(:name) || p.name.nil?

            v = flow(:local, d.__id__, p.name)
            v.open = true unless !odd && !BUILTIN[d.name].then { _1 && d.name != :initialize } && positional?(d) && (p.is_a?(Prism::RequiredParameterNode) || p.is_a?(Prism::OptionalParameterNode))
          end
        end
      end
      @literals.each do |n|
        params = n.parameters
        (params ? descendants(params) : []).each { |p| flow(:local, n.__id__, p.name).open = true if PARAMETERS.any? { p.is_a?(_1) } && p.name && scope_of(p).equal?(n) }
      end
      @nodes.each { |n| visit(n) }
    end

    # `method(:f)` のように、名前を書いて Method の値にするメソッド。文面に見えないところでも呼ばれうる。
    # 送る名前が動くまでわからない呼び出し（`send` など）があって、どのメソッドかわからなければ nil
    def valued_methods
      return nil if code.match?(/\b(?:send|__send__|public_send|alias|alias_method|method_missing|super)\b/n)

      calls = @nodes.grep(Prism::CallNode).select { |n| METHOD_VALUES.include?(n.name) }
      return nil if calls.size != code.scan(/\b(?:#{METHOD_VALUES.join("|")})\b/n).size

      calls.map do |n|
        a = n.arguments&.arguments || []
        return nil unless a.size == 1 && (a[0].is_a?(Prism::SymbolNode) || a[0].is_a?(Prism::StringNode))

        a[0].unescaped.to_sym
      end
    end

    # 値を2つ以上渡すかもしれない Enumerator があるか。配列などから作った `xs.each`・`xs.lazy` は、値を1つずつ渡す
    def odd_receivers?
      return true if code.match?(/\b(?:Enumerable|Enumerator|to_enum|enum_for|method_missing)\b/n)

      makers = @nodes.grep(Prism::CallNode).select { |n| n.block.nil? && MAKERS.include?(n.name) && n.receiver }
      stored = makers.any? { |n| !(@parent[n].is_a?(Prism::CallNode) && @parent[n].receiver.equal?(n)) }
      return false unless stored || code.match?(/\blazy\b/n)

      @nodes.grep(Prism::CallNode).any? { |n| (PAIRS + %i[each_entry zip]).include?(n.name) } || makers.any? { |n| HASH_TWO.include?(n.name) && kind_of(n.receiver) != :array } ||
        @nodes.grep(Prism::BlockArgumentNode).any? { |n| n.expression.is_a?(Prism::SymbolNode) && MAKERS.include?(n.expression.unescaped.to_sym) }
    end

    # 組み込みのクラスにもある名前でも、トップレベルのメソッドは private なので、このファイルの受け手のない呼び出しだけが届く
    # （each は Enumerable が呼ぶ）
    def only_called_here?(d)
      d.name != :each && d.receiver.nil? && unconditional?(d) && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode).nil? &&
        !code.match?(/\b(?:to_enum|enum_for|instance_eval|instance_exec|public|refine)\b/n)
    end

    def positional?(d)
      p = d.parameters
      p.nil? || (p.posts.empty? && p.rest.nil? && !p.keyword_rest.is_a?(Prism::ForwardingParameterNode))
    end

    # 届くブロックの集まり。`&b` があれば変数 b と同じ
    def blk_flow(d)
      b = d.parameters&.block&.name
      b ? flow(:local, d.__id__, b) : flow(:block, d.__id__)
    end

    def visit(n)
      case n
      when Prism::LocalVariableReadNode, Prism::ConstantReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode
        f = place(n)
        # クラスの名前や、読み込んだライブラリの定数
        f.open = true if n.is_a?(Prism::ConstantReadNode) && !@assigned[n.name]
        reach(n, f)
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOrWriteNode, Prism::ConstantWriteNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::GlobalVariableWriteNode
        place(n).open = true unless known?(n.value)
      when Prism::LocalVariableTargetNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableAndWriteNode, Prism::InstanceVariableTargetNode, Prism::GlobalVariableTargetNode, Prism::ConstantTargetNode
        place(n).open = true
      when Prism::ConstantPathNode
        flow(:constant, n.name).then { |f| f.lost = f.open = true } if n.name
      when Prism::YieldNode
        d = enclosing(n, Prism::DefNode)
        blk_flow(d).sites << site(:yield, n) if d
      when Prism::LambdaNode then born(Literal.new(n, true, true), n)
      when Prism::BlockNode
        up = @parent[n]
        if proc_maker?(up) then born(Literal.new(n, up.name == :lambda, true), up)
        else
          f = flow(:literal, n.__id__)
          l = Literal.new(n, false, up.is_a?(Prism::CallNode) && (candidates(up) || []).any? { |d| d.parameters&.block })
          f.lits << l
          up.is_a?(Prism::CallNode) ? block_to(up, f) : f.lost = true
        end
      when Prism::CallNode then passed(n)
      end
    end

    def born(literal, value)
      f = flow(:literal, literal.node.__id__)
      f.lits << literal
      reach(value, f)
    end

    # 変数の集まり
    def place(n)
      case n
      when *VARIABLES then flow(:local, scope_of(n).__id__, n.name)
      when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableTargetNode
        c = enclosing(n, Prism::DefNode)&.then { owner_class(_1) }
        f = flow(:ivar, c&.name, n.name)
        f.lost = f.open = true if c.nil? || inherited?(c.name) || c.superclass || code.match?(/\battr_\w+[^\n]*\W#{n.name.to_s.delete_prefix("@")}\b/n)
        f
      when Prism::GlobalVariableReadNode, Prism::GlobalVariableWriteNode, Prism::GlobalVariableTargetNode then flow(:global, n.name)
      else flow(:constant, n.name)
      end
    end

    # 値が、nil か、ここで集まりにしている Proc だけか
    def known?(e)
      case e
      when Prism::NilNode, Prism::LambdaNode, Prism::LocalVariableReadNode, Prism::ConstantReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode then true
      when Prism::CallNode then proc_maker?(e) || (!BUILTIN[e.name] && @defs.key?(e.name))
      when Prism::ParenthesesNode then !unwrap(e).equal?(e) && known?(unwrap(e))
      when Prism::OrNode then known?(e.left) && known?(e.right)
      when Prism::IfNode then [e.statements, e.subsequent&.then { _1.is_a?(Prism::ElseNode) ? _1.statements : nil }].all? { |s| s && known?(s.body.last) }
      else false
      end
    end

    # 式 e の値（f の Proc）が、まわりの文面でどこへ行くか
    def reach(e, f)
      f = root(f)
      up = @parent[e]
      case up
      when Prism::ParenthesesNode, Prism::ElseNode then reach(up, f)
      when Prism::StatementsNode
        return unless up.body.last.equal?(e)

        out = @parent[up]
        case out
        when Prism::ParenthesesNode, Prism::IfNode, Prism::UnlessNode, Prism::ElseNode then reach(out, f)
        when Prism::DefNode then returned(out, f)
        when Prism::ProgramNode, Prism::WhileNode, Prism::UntilNode, Prism::ClassNode, Prism::ModuleNode then nil
        else f.lost = true
        end
      when Prism::LocalVariableWriteNode, Prism::LocalVariableOrWriteNode, Prism::ConstantWriteNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::GlobalVariableWriteNode
        join(place(up), f)
        reach(up, f)
      when Prism::IfNode, Prism::UnlessNode then reach(up, f) unless up.predicate.equal?(e)
      when Prism::AndNode then reach(up, f) unless up.left.equal?(e)
      when Prism::OrNode then reach(up, f)
      when Prism::OptionalParameterNode then join(flow(:local, scope_of(up).__id__, up.name), f)
      when Prism::DefinedNode then nil
      when Prism::CallNode
        if !up.receiver.equal?(e) then f.lost = true
        elsif CALLS.include?(up.name) then f.sites << site(:call, up)
        elsif INFOS.include?(up.name) && up.arguments.nil? then f.infos << up
        elsif !(%i[nil? !].include?(up.name)) then f.lost = true
        end
      when Prism::ArgumentsNode
        if !@parent[up].is_a?(Prism::ReturnNode) then argument(up, e, f)
        elsif up.arguments.size == 1 && (d = enclosing(up, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)).is_a?(Prism::DefNode) then returned(d, f)
        else f.lost = true
        end
      when Prism::BlockArgumentNode then @parent[up].is_a?(Prism::CallNode) ? block_to(@parent[up], f) : f.lost = true
      else f.lost = true
      end
    end

    # メソッド d の値になる。d の名前の呼び出しが、全部そのままの形で文面にあるときだけたどる
    def returned(d, f)
      return join(flow(:return, d.__id__), f) unless @valued.nil? || @valued.include?(d.name) || BUILTIN[d.name] || d.name.end_with?("=")

      f.lost = true
      flow(:return, d.__id__).open = true
    end

    def argument(args, e, f)
      c = @parent[args]
      ds = c.is_a?(Prism::CallNode) ? candidates(c) : nil
      i = args.arguments.index { _1.equal?(e) }
      return f.lost = true if ds.nil? || ds.empty? || args.arguments.first(i).any?(Prism::SplatNode) || (BUILTIN[c.name] && c.name != :new && c.receiver && !c.receiver.is_a?(Prism::SelfNode))

      ds.each do |d|
        p = d.parameters && positional?(d) ? (d.parameters.requireds + d.parameters.optionals)[i] : nil
        p.respond_to?(:name) ? join(flow(:local, d.__id__, p.name), f) : f.lost = true
      end
    end

    # 呼び出し c が渡す引数とブロックに、集まりにしていない値があるか
    def passed(c)
      # クラスの分からない new は、どの initialize にも届きうる
      if c.name == :new && candidates(c).nil?
        @defs.fetch(:initialize, []).each { |d| [blk_flow(d), *(d.parameters&.requireds.to_a + d.parameters&.optionals.to_a).filter_map { |p| flow(:local, d.__id__, p.name) if p.respond_to?(:name) }].each { _1.open = true } }
      end
      # `to_enum(:f)` の Enumerator は、f の yield が渡した値の数を見る
      (c.arguments&.arguments.to_a.first(1).grep(Prism::SymbolNode).flat_map { @defs.fetch(_1.unescaped.to_sym, []) }).each { blk_flow(_1).open = true } if %i[to_enum enum_for].include?(c.name)
      (BUILTIN[c.name] ? [] : @defs.fetch(c.name, [])).each { |d| reach(c, flow(:return, d.__id__)) }
      (candidates(c) || []).each do |d|
        b = c.block
        blk_flow(d).open = true if b.is_a?(Prism::BlockArgumentNode) && !(b.expression && known?(b.expression))
        next if d.parameters.nil?

        as = c.arguments&.arguments || []
        (d.parameters.requireds + d.parameters.optionals).each_with_index do |p, i|
          next unless p.respond_to?(:name)

          a = as[i]
          flow(:local, d.__id__, p.name).open = true if as.first(i + 1).any?(Prism::SplatNode) || (a && !known?(a)) || (a.nil? && p.is_a?(Prism::OptionalParameterNode) && !known?(p.value))
        end
      end
    end

    # c が呼びうる、このファイルの def。分からなければ nil
    def candidates(c)
      return @defs.fetch(c.name, []) unless c.name == :new

      r = c.receiver
      return nil unless r.is_a?(Prism::ConstantReadNode)
      return [] if @nodes.grep(Prism::ClassNode).none? { |k| k.name == r.name }

      own = @defs.fetch(:initialize, []).select { |d| owner_class(d)&.name == r.name }
      own.empty? ? nil : own
    end

    def block_to(c, f)
      ds = candidates(c)
      return root(f).lost = true if ds.nil?

      ds.each { |d| join(blk_flow(d), f) }
      return unless ds.empty? || (BUILTIN[c.name] && c.name != :new && c.receiver && !c.receiver.is_a?(Prism::SelfNode))

      n = core_count(c)
      f = root(f)
      return f.sites << site(:exec, c) if n.nil? && c.name == :instance_exec && !@defs.key?(:instance_exec)

      n.nil? ? f.lost = true : f.sites << (n == :hash ? Site.new(:hash, c, nil, nil) : Site.new(:core, c, nil, n))
    end

    def site(kind, n)
      as = n.arguments&.arguments || []
      *as, kh = as if as.last.is_a?(Prism::KeywordHashNode)
      Site.new(kind, n, as, as.any?(Prism::SplatNode) || as.any?(Prism::ForwardingArgumentsNode) ? nil : as.size, kh)
    end

    # 組み込みのメソッド c が、ブロックに渡す値の数。受け手が Hash かで変わるときは :hash
    def core_count(c)
      as = c.arguments&.arguments || []
      r = c.receiver
      if r.nil? then return %i[loop catch].include?(c.name) ? COUNTS[c.name] : nil
      elsif r.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(r.name) then return c.name == :new ? { Array: 1, Hash: 2 }[r.name] : nil
      elsif %i[instance_exec].include?(c.name) then return as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } ? nil : as.size
      end

      n = COUNTS[c.name]
      # `h.merge(*hs) { … }` は、HelperPass が受け持つ
      return nil if n == 3 && c.arguments&.arguments&.any?(Prism::SplatNode)
      kind = kind_of(r)
      return nil if n.nil? || kind == :unknown

      if @odd_receivers && kind.nil? && !PACKED.include?(c.name)
        return nil if @unsure.nil? || helpers_redefined?

        @unsure[c] = true
      end
      return SPREAD.include?(c.name) ? 2 : n if kind == :pairs
      return kind == :hash ? 2 : kind.nil? ? :hash : 1 if HASH_TWO.include?(c.name)

      n
    end

    # 受け手の値の種類（分からなければ nil、数え方の分からない Enumerator は :unknown）
    def kind_of(r)
      r = unwrap(r)
      case r
      when Prism::ArrayNode, Prism::RangeNode, Prism::IntegerNode, Prism::StringNode, Prism::InterpolatedStringNode then :array
      when Prism::HashNode then :hash
      when Prism::LocalVariableReadNode
        ks = variables[scope_of(r)][r.name].grep_v(Prism::LocalVariableReadNode).map { |w| w.is_a?(Prism::LocalVariableWriteNode) && !w.value.is_a?(Prism::LocalVariableReadNode) ? kind_of(w.value) : nil }.uniq
        ks.size == 1 && ks[0] != :pairs && ks[0] != :unknown ? ks[0] : nil
      when Prism::CallNode
        # 自作の同じ名前のメソッドもあれば、組み込みのものが返す Enumerator かもしれない
        return (:unknown if r.block.nil? && (PAIRS + HASH_TWO - %i[to_h]).include?(r.name)) if @defs.key?(r.name)
        return :pairs if r.block.nil? && PAIRS.include?(r.name)
        return HASH_TWO.include?(r.name) ? :unknown : :array if r.block.nil? && MAKERS.include?(r.name) && (r.arguments.nil? || %i[each_slice each_cons upto downto step].include?(r.name))
        return :array if ARRAYS.include?(r.name)

        HASHES.include?(r.name) ? :hash : nil
      end
    end

    # --- 書き換え ---

    def rewrite(f)
      raise GiveUp if f.sites.any? { |s| heredocs_in?(s.node) && s.kind != :yield && !s.node.block.is_a?(Prism::BlockNode) } || f.lits.any? { |l| heredocs_in?(l.node.parameters) if l.node.parameters }
      # Hash のメソッドは、渡された lambda の引数の数を見て、値の渡し方を変える
      raise GiveUp if f.lits.any?(&:lambda) && f.sites.any? { |s| s.kind == :core && kind_of(s.node.receiver) != :array }
      return hash_sites(f) if f.sites.any? { _1.kind == :hash }
      return uncalled(f) if f.sites.empty? && f.lits.any? { |l| l.shape && twice?(l) }

      blocks = blocks_mode(f)
      mode = keywords_mode(f)
      infos(f)
      # Hash に書いた組は、キーワードを受け取るものがなければ、最後の値になる
      ns = f.sites.map { |s| s.n && mode == :value && s.keywords ? s.n + 1 : s.n }.uniq
      n = ns.empty? ? 0 : ns[0]
      if ns.size <= 1 && n && (mode != :pass || f.lits.all? { |l| l.keyed? && !l.refuses_keywords? && !(n == 1 && splats?(l, l.shape)) })
        f.lits.each { |l| fit(l, n, blocks, f, mode) if needy?(l) || blocks == :pass }
        f.sites.each do |s|
          next if blocks == :none && mode == :none || (blocks != :pass && mode != :pass && s.keywords.nil? && !(blocks == :ignored && s.node.block))

          @edits[s.node] = -> { site_text(s, blocks, mode, false) }
        end
      else
        raise GiveUp if f.open || f.sites.any? { |s| s.kind == :core && (!s.node.block.is_a?(Prism::BlockArgumentNode) || s.node.name == :instance_exec) }
        # 数が合わない lambda の「given」は、`*xs` とキーワードの両方がある呼び出しでは、渡した数と違うことがある
        @vague = f.sites.any? { |s| s.args && (miscounted?(s.node) || (s.keywords && s.args.any?(Prism::SplatNode))) }

        f.lits.each { |l| gather(l, blocks, f, mode) }
        f.sites.each { |s| @edits[s.node] = -> { site_text(s, blocks, mode, true) } }
      end
    end

    # 同じ名前の引数（`_`）が2つあるか
    def twice?(l) = own_names(l, l.shape).then { |ns| ns.uniq.size != ns.size }

    # どこからも呼ばない Proc。`f.parameters` などは書いた引数の形で決まり、中身は動かない
    def uncalled(f)
      raise GiveUp if f.open || f.lits.any? { |l| heredocs_in?(l.node) }

      l = f.lits.size == 1 ? f.lits[0] : raise(GiveUp)
      raise GiveUp if l.node.parameters.locals.any? || l.shape.keyword_rest.is_a?(Prism::ForwardingParameterNode) || f.infos.any?(&:safe_navigation?)

      f.infos.each { |c| @edits[c] = -> { info_text(l, c.name, l.shape) } }
      @edits[l.node] = -> { l.node.is_a?(Prism::LambdaNode) ? refused_text(l.node, [], "#{PREFIX}out_of_model(\"a Proc whose parameters share a name\")") : "{ #{PREFIX}out_of_model(\"a Proc whose parameters share a name\")#{"\n" * l.node.slice.b.count("\n")} }" }
    end

    # 渡すキーワードの扱い。:none は渡すところがない、:value は Hash に書いて最後の値にする（受け取る Proc がなく、組が必ずある）、
    # :pass は Hash にして値の後ろの引数で渡す
    def keywords_mode(f)
      given = f.sites.select(&:keywords)
      raise GiveUp if f.lits.any?(&:keyed?) && @nodes.grep(Prism::DefNode).any? { |d| HASH_HELPERS.include?(d.name) && CORE_NAMES.include?(owner_class(d)&.name) }
      return :none if given.empty?
      raise GiveUp if f.open || given.any? { |s| uncopied?(s.node) || !splat_hash?(s.keywords.elements) }
      return :value if f.lits.none?(&:keyed?) && given.all?(&:surely_keyed?)
      raise GiveUp if f.sites.any? { |s| s.kind == :core && (!s.node.block.is_a?(Prism::BlockArgumentNode) || s.node.name == :instance_exec) }

      :pass
    end

    HASH_HELPERS = %i[key? keys reject include? empty? map join merge].freeze

    # 文面に見えないところでも呼ばれる Proc でも、どれもキーワードを受け取らないと分かれば、`f.call(k: v)` は `f.call({k: v})`
    def hash_arguments(f)
      raise GiveUp if f.lits.any?(&:keyed?) || f.sites.any? { |s| s.keywords && (heredocs_in?(s.node) || s.args.any?(Prism::ForwardingArgumentsNode)) } || keywords_mode(f) != :value
      # 数が合わない lambda の「given」は、`*xs` とキーワードの両方がある呼び出しでは、渡した数と違うことがある（rewrite の @vague と同じ）
      raise GiveUp if f.sites.any? { |s| s.keywords && s.args.any?(Prism::SplatNode) } && code.match?(/->|\blambda\b/n)

      f.sites.each { |s| @edits[s.keywords] = -> { hash_text(s.keywords.elements) } if s.keywords && s.kind == :call && s.node.opening_loc }
      f.sites.each { |s| @edits[s.node] = -> { "yield(#{[*s.args.map { text(_1) }, hash_text(s.keywords.elements)].join(", ")})" } if s.keywords && s.kind == :yield }
    end

    # Proc に渡すブロックの扱い。:none は渡さない（`&b` は nil）、:pass は最後の引数で渡す、:ignored は受け取る Proc がない
    def blocks_mode(f)
      takes = f.lits.any? { |l| l.shape&.block }
      given = f.sites.select { |s| s.kind == :call && s.node.block }
      return given.empty? ? :none : :ignored if !takes || given.empty?

      raise GiveUp if f.open || f.sites.any? { _1.kind != :call } || given.any? do |s|
        b = s.node.block
        b.is_a?(Prism::BlockNode) ? jumps?(b.body, Prism::BreakNode, Prism::RedoNode) || complex?(b) : b.expression.nil?
      end

      :pass
    end

    # `f.arity` などは、書いた引数の形で決まる
    def infos(f)
      return if f.infos.empty?
      raise GiveUp if f.open || f.lits.size != 1

      l = f.lits[0]
      f.infos.each { |c| raise GiveUp if c.safe_navigation?; @edits[c] = -> { info_text(l, c.name) } }
    end

    def info_text(l, name, p = nil)
      return l.lambda.to_s if name == :lambda?

      p ||= checked(l)
      if name == :arity
        return "0" if p.nil?

        # 必須のキーワード引数は、必須の引数1つに数える
        need, most = limits(p)
        need += 1 unless (required = l.required_keywords).empty?
        most += 1 if most && (!required.empty? || (l.keyed? && !l.refuses_keywords?))
        return (most.nil? || (l.lambda && need != most) ? -need - 1 : need).to_s
      end

      kind = l.lambda ? ":req" : ":opt"
      show = ->(k, x) { x.respond_to?(:name) && x.name ? "[#{k}, :#{x.name}]" : "[#{k}]" }
      list = p.nil? ? [] : p.requireds.map { show.(kind, _1) } + p.optionals.map { show.(":opt", _1) } + (p.rest.is_a?(Prism::RestParameterNode) ? [p.rest.name ? show.(":rest", p.rest) : "[:rest, :*]"] : []) + p.posts.map { show.(kind, _1) } +
             p.keywords.partition { _1.is_a?(Prism::RequiredKeywordParameterNode) }.zip(%w[:keyreq :key]).flat_map { |ks, k| ks.map { |x| show.(k, x) } } +
             (l.refuses_keywords? ? ["[:nokey]"] : p.keyword_rest ? [p.keyword_rest.name ? show.(":keyrest", p.keyword_rest) : "[:keyrest, :**]"] : []) + (p.block ? [show.(":block", p.block)] : [])
      "[#{list.join(", ")}]"
    end

    # 書き換えられる形の引数か調べて返す
    def checked(l)
      ps = l.node.parameters
      return nil if ps.nil?
      raise GiveUp unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty?

      p = ps.parameters or return nil
      raise GiveUp if jumps?(l.node.body, Prism::RedoNode) || p.keywords.any? { KeywordPass::RESERVED.include?(_1.name) } || p.keyword_rest.is_a?(Prism::ForwardingParameterNode)

      names = own_names(l, p)
      # 既定値の中の `b` が、後ろの引数の名前と同じメソッドの呼び出し
      defaults = p.optionals + p.keywords.grep(Prism::OptionalKeywordParameterNode)
      raise GiveUp if names.uniq.size != names.size || defaults.any? { |o| descendants(o.value).any? { |x| x.is_a?(Prism::CallNode) && x.variable_call? && names.include?(x.name) } }

      # 分解する引数の中身は、既定値を読んだ後に入る。既定値からは、いつも nil に見える
      split = (p.requireds + p.posts).grep(Prism::MultiTargetNode).flat_map { |m| descendants(m).grep(Prism::RequiredParameterNode).map(&:name) }
      raise GiveUp if !split.empty? && defaults.any? { |o| descendants(o.value).any? { |x| x.is_a?(Prism::LocalVariableReadNode) && split.include?(x.name) } }

      p
    end

    def own_names(l, p) = descendants(p).select { |x| PARAMETERS.any? { x.is_a?(_1) } && scope_of(x).equal?(l.node) }.map(&:name).compact

    # 本体の先頭で代入する名前
    def assigned(l, name) = visible_outside?(l.node, name) ? rename(l.node, name) : name.to_s

    def splats?(l, p)
      return false if l.lambda || p.nil?

      need = p.requireds.size + p.posts.size
      need.positive? ? need + p.optionals.size > 1 || !p.rest.nil? : p.optionals.size > 1
    end

    # n 個の値を受け取る形にする
    def fit(l, n, blocks, f, mode)
      h = temp if mode == :pass
      list, pre, refused = fitted(l, n, exact: blocks == :pass || mode == :pass, keywords: h, sites: f.sites)
      list << h if h
      b = l.shape&.block
      if blocks == :pass
        list += [b&.name ? b.name.to_s : temp]
      elsif b&.name
        pre.unshift("#{assigned(l, b.name)} = nil")
      end
      @edits[l.node] = refused ? -> { refused_text(l.node, list, pre[-1]) } : -> { literal_text(l.node, list, pre) }
    end

    # [引数の名前, 本体の前に置く文, 引数の数がいつも合わないか]。keywords は、キーワードの Hash を受け取る引数の名前（渡されなければ nil）
    def fitted(l, n, exact: false, keywords: nil, sites: [])
      list, pre, refused = placed(l, n, exact:)
      return [list, pre, refused] if refused || !l.keyed?

      [list, missing_or_unknown(l, keywords, sites) + pre + keyword_values(l, keywords), false]
    end

    # 足りないキーワードと知らないキーワードの例外。既定値の式より先に調べる。渡すところの文面で決まることは調べない
    def missing_or_unknown(l, h, sites)
      required = l.required_keywords
      return required.empty? ? [] : ["raise(ArgumentError, \"missing keyword#{"s" if required.size > 1}: #{required.map { _1.inspect.gsub("\"", "\\\"") }.join(", ")}\")"] if h.nil?

      given = sites.map { |s| (s.keywords&.elements || []).map { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) ? e.key.unescaped.to_sym : nil } }
      names = l.shape.keywords.map(&:name)
      out = []
      out.concat(refuse_keys("missing", "#{required.inspect} - #{h}.keys")) unless given.all? { |ks| (required - ks).empty? }
      out.concat(refuse_keys("unknown", "#{h}.keys - #{names.inspect}")) unless l.shape.keyword_rest || given.all? { |ks| (ks - names).empty? }
      out
    end

    def refuse_keys(kind, keys)
      bad = temp
      ["#{bad} = #{keys}", "raise(ArgumentError, \"#{kind} keyword\" + (#{bad}.size > 1 ? \"s: \" : \": \") + #{bad}.map { |k| k.inspect }.join(\", \")) unless #{bad}.empty?"]
    end

    # キーワード引数に値を入れる文
    def keyword_values(l, h)
      p = l.shape
      out = p.keywords.map do |k|
        var = assigned(l, k.name)
        key = k.name.inspect
        next "#{var} = #{h ? "#{h}[#{key}]" : "nil"}" if k.is_a?(Prism::RequiredKeywordParameterNode)

        h ? -> { "#{var} = #{h}.key?(#{key}) ? #{h}[#{key}] : (#{text(k.value)})" } : -> { "#{var} = #{text(k.value)}" }
      end
      r = p.keyword_rest
      return out unless r.is_a?(Prism::KeywordRestParameterNode) && r.name

      names = p.keywords.map(&:name)
      x = temp
      out << "#{assigned(l, r.name)} = #{h.nil? ? "{}" : names.empty? ? h : "#{h}.reject { |#{x}, _| #{names.inspect}.include?(#{x}) }"}"
    end

    # 引数の数がいつも合わない lambda。本体は動かない
    def refused_text(n, list, error)
      gap = "\n" * n.slice.count("\n")
      "#{n.is_a?(Prism::LambdaNode) ? "->(#{list.join(", ")}) #{n.opening}" : "#{n.opening} |#{list.join(", ")}|"} #{error}#{gap} #{n.closing}"
    end

    # exact: 引数の数をちょうど n にする（後ろに `&b` の引数を足せるように）
    def placed(l, n, exact: false)
      p = checked(l)
      return [Array.new(l.lambda || exact ? n : 0) { temp }, l.lambda && n.positive? ? [refuse(n.to_s, 0, 0)] : [], l.lambda && n.positive?] if p.nil?

      need, most = limits(p)
      named = p.rest.is_a?(Prism::RestParameterNode) && p.rest.name
      if l.lambda && (n < need || (most && n > most))
        return [Array.new(n) { temp }, [refuse(n.to_s, need, most, l)], true]
      elsif !exact && !l.lambda && !named && p.optionals.empty? && p.posts.empty?
        # 名前のない `*` と `|a, |` は、値を捨てるだけ
        pre = []
        list = p.requireds.map { |x| x.is_a?(Prism::MultiTargetNode) ? temp.tap { |t| pre.concat(spread(l, x, t)) } : x.name.to_s }
        return [p.rest && list.size == 1 ? [*list, temp] : list, pre]
      elsif n == 1 && splats?(l, p)
        v, t = temp, temp
        return [[v], ["#{t} = #{v}.is_a?(Array) ? #{v} : [#{v}]", *distribute(l, p, t)]]
      end

      given = [need, n].max
      given = [given, most].min if most
      list = Array.new(n)
      pre = []
      parts = []
      take = lambda do |x, i|
        next x.is_a?(Prism::MultiTargetNode) ? parts.concat(spread(l, x, "nil")) : pre << "#{assigned(l, x.name)} = nil" if i >= n
        next list[i] = x.name.to_s unless x.is_a?(Prism::MultiTargetNode)

        parts.concat(spread(l, x, list[i] = temp))
      end
      p.requireds.each_with_index { |x, i| take.(x, i) }
      p.posts.each_with_index { |x, i| take.(x, given - p.posts.size + i) }
      extra = (p.requireds.size...(given - p.posts.size)).to_a
      late = []
      p.optionals.each { |o| (i = extra.shift) ? list[i] = o.name.to_s : late << default(l, o) }
      pre << "#{assigned(l, p.rest.name)} = [#{extra.map { |i| list[i] = temp }.join(", ")}]" if named
      [list.map { _1 || temp }, pre + late + parts]
    end

    def limits(p)
      need = p.requireds.size + p.posts.size
      [need, p.rest.is_a?(Prism::RestParameterNode) ? nil : need + p.optionals.size]
    end

    def refuse(given, need, most, l = nil)
      expected = most.nil? ? "#{need}+" : [need, most].uniq.join("..")
      required = l&.required_keywords || []
      expected += "; required keyword#{"s" if required.size > 1}: #{required.join(", ")}" unless required.empty?
      "raise(ArgumentError, \"wrong number of arguments (given #{given}, expected #{expected})\")"
    end

    def default(l, o)
      name = assigned(l, o.name)
      -> { "#{name} = #{text(o.value)}" }
    end

    # 値を1つの配列で受け取る形にする
    def gather(l, blocks, f, mode)
      p = checked(l)
      need, most = p ? limits(p) : [0, 0]
      only_rest = p && p.compact_child_nodes == [p.rest] && p.rest.is_a?(Prism::RestParameterNode) && p.rest.name
      t = only_rest ? rest_list(l, p.rest.name) : temp
      pre = []
      h = temp if mode == :pass
      # キーワードを書いた呼び出しは、`**{}` でも配列を分けて渡さない。必須の引数だけのブロックは、中身が空なら分ける
      if h
        blank = "(#{h}.nil? || #{h}.empty?)"
        unsplit = p&.compact_child_nodes&.all? { |x| x.is_a?(Prism::RequiredParameterNode) || x.is_a?(Prism::MultiTargetNode) || x.is_a?(Prism::ImplicitRestNode) } ? blank : "#{h}.nil?"
        pre << "raise(ArgumentError, \"no keywords accepted\") unless #{blank}" if l.refuses_keywords?
      end
      pre << "#{t} = #{t}[0] if #{"#{unsplit} && " if h}#{t}.size == 1 && #{t}[0].is_a?(Array)" if splats?(l, p)
      # `:f.to_proc.call(x, k: 1)` は、f にキーワードとして渡す。値の Hash にすると違うものになる
      forwards = %I[#{PREFIX}symbol_proc #{PREFIX}to_proc].include?(enclosing(l.node, Prism::DefNode)&.name)
      pre << (forwards ? "#{PREFIX}out_of_model(\"keywords given to a Proc made from a Symbol or a Method\") unless #{blank}" : "#{t} = #{t} + [#{h}] unless #{blank}") if h && !l.keyed?
      if l.lambda
        tests = [("#{t}.size < #{need}" if need.positive?), ("#{t}.size > #{most}" if most)].compact
        tests = ["#{t}.size != #{need}"] if need == most
        pre << "#{@vague ? "#{PREFIX}out_of_model(\"a lambda called with *x and the wrong number of arguments\")" : refuse("\#{#{t}.size}", need, most, l)} if #{tests.join(" || ")}" unless tests.empty?
      end
      if l.keyed? && !l.refuses_keywords?
        pre << "#{h} = {} if #{h}.nil?" if h
        pre.concat(missing_or_unknown(l, h, f.sites))
      end
      pre.concat(distribute(l, p, t)) if p && !only_rest
      pre.concat(keyword_values(l, h)) if l.keyed?
      b = p&.block&.name
      pre.unshift("#{assigned(l, b)} = nil") if b && blocks != :pass
      list = [t, *h, *(b ? b.to_s : temp if blocks == :pass)]
      @edits[l.node] = -> { literal_text(l.node, list, pre) }
    end

    # `*x` だけのリテラルで、値の並びを入れる引数の名前
    def rest_list(_l, name) = name.to_s

    # 配列 t の要素を引数に入れる文
    def distribute(l, p, t)
      lead, opts, posts = p.requireds.size, p.optionals.size, p.posts.size
      need = lead + posts
      out, parts = p.requireds.each_with_index.partition { |x, _| !x.is_a?(Prism::MultiTargetNode) }.map { |xs| xs.flat_map { |x, i| put(l, x, "#{t}[#{i}]") } }
      # 後ろの必須の引数の前にある値の数
      at = if posts.zero? then nil
           elsif p.rest then "(#{t}.size > #{need} ? #{t}.size - #{posts} : #{lead})"
           elsif opts.positive? then "(#{t}.size > #{need + opts} ? #{lead + opts} : #{t}.size > #{need} ? #{t}.size - #{posts} : #{lead})"
           else lead.to_s
           end
      p.posts.each_with_index { |x, i| (x.is_a?(Prism::MultiTargetNode) ? parts : out).concat(put(l, x, "#{t}[#{at}#{" + #{i}" if i.positive?}]")) }
      if p.rest.is_a?(Prism::RestParameterNode) && p.rest.name
        name = assigned(l, p.rest.name)
        out << (posts.zero? ? "#{name} = #{t}.drop(#{lead + opts})" : "#{name} = #{t}.size > #{need + opts} ? #{t}.drop(#{lead + opts}).take(#{t}.size - #{need + opts}) : []")
      end
      p.optionals.each_with_index do |o, i|
        var = assigned(l, o.name)
        out << -> { "#{var} = #{t}.size > #{need + i} ? #{t}[#{lead + i}] : (#{text(o.value)})" }
      end
      out + parts
    end

    def put(l, x, value) = x.is_a?(Prism::MultiTargetNode) ? spread(l, x, value) : ["#{assigned(l, x.name)} = #{value}"]

    # 分解する引数 `(a, (b, *c))` に value を入れる文
    def spread(l, m, value)
      return ["#{m.lefts.map { assigned(l, _1.name) }.join(", ")} = #{value}"] if m.rest.nil? && m.rights.empty? && m.lefts.size > 1 && m.lefts.all?(Prism::RequiredParameterNode)

      v, t = temp, temp
      a, z = m.lefts.size, m.rights.size
      out = ["#{v} = #{value}", "#{t} = #{v}.is_a?(Array) ? #{v} : [#{v}]"]
      m.lefts.each_with_index { |x, i| out.concat(put(l, x, "#{t}[#{i}]")) }
      m.rights.each_with_index { |x, i| out.concat(put(l, x, "#{t}[(#{t}.size > #{a + z} ? #{t}.size - #{z} : #{a})#{" + #{i}" if i.positive?}]")) }
      r = m.rest.is_a?(Prism::SplatNode) ? m.rest.expression : nil
      out << "#{assigned(l, r.name)} = #{z.zero? ? "#{t}.drop(#{a})" : "#{t}.size > #{a + z} ? #{t}.drop(#{a}).take(#{t}.size - #{a + z}) : []"}" if r
      out
    end

    # --- 渡す側 ---

    # 渡すところ s の文面。gathered なら、値を1つの配列にする
    def site_text(s, blocks, mode, gathered)
      c = s.node
      hash = s.keywords ? hash_text(s.keywords.elements) : nil
      xs = Array.new(s.n) { temp } if s.kind == :core
      values = xs || s.args.map { text(_1) }
      values << hash if mode == :value && hash
      if gathered
        raise GiveUp if (s.args || []).any?(Prism::ForwardingArgumentsNode)

        values = [s.args&.any?(Prism::SplatNode) ? "#{splat_array_text(s.args)}#{" + [#{hash}]" if mode == :value && hash}" : "[#{values.join(", ")}]"]
      end
      # 1つにまとめるときは、キーワードを書いたかで配列の分け方が変わるので、書いていなければ nil を渡す
      # instance_exec だけは、`**h` の中身が空なら、書いていないのと同じに分ける
      hash = some_or_nil(hash) if hash && gathered && s.kind == :exec && !s.surely_keyed?
      values += [hash || (gathered ? "nil" : "{}")] if mode == :pass
      return handed_text(c, xs, values.join(", ")) if s.kind == :core
      return "yield(#{values.join(", ")})" if s.kind == :yield
      return "#{"#{text(c.receiver)}#{c.call_operator}" if c.receiver}instance_exec(#{[*values, *(text(c.block) if c.block.is_a?(Prism::BlockArgumentNode))].join(", ")})#{" #{text(c.block)}" if c.block.is_a?(Prism::BlockNode)}" if s.kind == :exec

      raise GiveUp if blocks == :ignored && c.block.is_a?(Prism::BlockArgumentNode)
      values << (c.block.nil? ? "nil" : c.block.is_a?(Prism::BlockNode) ? "proc #{text(c.block)}" : c.block.expression.is_a?(Prism::SymbolNode) ? "(#{text(c.block.expression)}).to_proc" : text(c.block.expression)) if blocks == :pass
      "#{text(c.receiver)}#{c.call_operator || "."}call(#{values.join(", ")})"
    end

    def some_or_nil(hash) = "((#{x = temp} = #{hash}).empty? ? nil : #{x})"

    def handed_text(c, xs, values)
      as = c.arguments&.arguments || []
      args = as.empty? ? "" : "(#{render(as[0].location.start_offset, c.arguments.location.end_offset, as)})"
      "#{"#{text(c.receiver)}#{c.call_operator}" if c.receiver}#{c.name}#{args} { #{"|#{xs.join(", ")}| " unless xs.empty?}#{text(c.block.expression)}.call(#{values}) }"
    end

    # `h.select { |*r| … }` は、受け手が Hash なら値を2つ、ほかは1つ渡す
    def hash_sites(f)
      s = f.sites[0]
      l = f.lits[0]
      c = s.node
      raise GiveUp unless f.sites.size == 1 && f.lits.size == 1 && c.block.equal?(l.node) && !c.safe_navigation? && l.shape.block.nil?

      one, two = [1, 2].map { |n| fitted(l, n).first(2) }
      # 引数の名前が同じなら、どちらでも同じに動く
      return @edits[l.node] = -> { literal_text(l.node, *one) } if one[1].empty? && two[1].empty? && one[0].size > 1

      raise GiveUp if c.location.slice.include?("\n")

      r = temp
      call = ->(parts) { "#{r}.#{c.name}#{render(c.message_loc.end_offset, l.node.location.start_offset, [c.arguments].compact)}".b + literal_text(l.node, *parts) }
      @edits[c] = lambda do
        out = "(#{r} = (#{text(c.receiver)}); #{r}.is_a?(Hash) ? ".b + call.(two) + " : ".b + call.(one) + ")".b
        out.bytesize > SplatPass::LIMIT ? inner(c) : out
      end
    end
  end
end
