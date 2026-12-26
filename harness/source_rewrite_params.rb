# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_procs"
require_relative "source_rewrite_splat"

# def の引数のうち、ほかの段が残したもの（docs/decisions/2026-12-24-proc-keywords.md）
module SourceRewrite
  # クラスの関数の `&b` と、`C.new(&b)`・`C.f(&b)`。
  #
  # 意味論は、クラスの関数の `&b` と、クラスを受け手にした呼び出しの `&b` を読まない。`def self.f(x, &b)` を `def self.f(x, b)` に、
  # `C.f(1) { … }` を `C.f(1, proc { … })`、ブロックのない `C.f(1)` を `C.f(1, nil)` にする。同じ名前の def と呼び出しが
  # 全部書き換えられるときだけ（RestPass と同じ調べ方）。
  #
  # `&x` の x が Proc か nil かわからないときは、`&` と同じ変換をする関数 `__sr_block_value(x)` を通す。
  class ExplicitBlockPass < RestPass
    include Scopes
    include Prelude

    # BUILTIN にないクラス（Mutex など）のメソッド
    OTHERS = %i[Mutex Queue SizedQueue ConditionVariable Dir File Binding Enumerator Process ObjectSpace TracePoint ThreadGroup Ractor]
             .flat_map { |c| Object.const_get(c).instance_methods(false) }.to_h { [_1, true] }.freeze

    private

    def plan
      return unless @nodes.any?(Prism::BlockParameterNode)
      return if asks_shape? || code.match?(/\b(?:ruby2_keywords)\b|\.args\b/n)

      @classes = @nodes.grep(Prism::ClassNode).group_by { _1.name }
      build_groups
      chosen = @groups.values.select { |g| g.ok && target?(g) && needed?(g) }
      # super が渡すブロックは、行き先と一緒に書き換えるものだけ
      loop do
        kept = chosen.select { |g| convertible?(g, chosen) }
        break if kept.size == chosen.size

        chosen = kept
      end
      chosen.each do |g|
        g.defs.each { |d, _| @edits[d] = -> { def_text(d) } }
        g.calls.each { |c| @edits[c] = -> { call_text(c, g.defs[0][0].parameters.requireds.size) } }
      end
      prepend_definitions { BLOCK_VALUE } if chosen.any? { |g| g.calls.any? { |c| unknown_block?(c) && !made_block?(c) } }
    end

    # Hash にも to_proc がある。Symbol と Hash と Method から作る Proc は、ここでは作らない
    BLOCK_VALUE = "def #{PREFIX}block_value(x); return(x) if x.nil? || x.is_a?(Proc); " \
                  "#{PREFIX}out_of_model(\"a block made from a value that is not a Proc\") if x.is_a?(Symbol) || x.is_a?(Hash) || x.is_a?(Method); " \
                  "raise(TypeError, \"no implicit conversion of \#{x.class} into Proc\"); end; "

    def unknown_block?(c) = c.block.is_a?(Prism::BlockArgumentNode) && !c.block.expression.is_a?(Prism::NilNode) && !proc_value?(c.block.expression)

    def target?(g) = g.defs.all? { |d, _| d.parameters&.block&.name }

    def needed?(g)
      g.defs.any? { |d, _| owner_class(d) && singleton_def?(d) || enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode) } ||
        g.calls.any? { |c| c.is_a?(Prism::CallNode) && c.block.is_a?(Prism::BlockArgumentNode) && (c.name == :new || c.receiver.is_a?(Prism::ConstantReadNode)) }
    end

    def convertible?(g, chosen)
      return false if outside?(g) || (g.key.is_a?(Symbol) && (builtin_name?(g) || KeywordPass.instance_method(:dynamic?).bind_call(self)))

      ps = g.defs.map { |d, _| d.parameters }
      return false unless g.defs.all? { |d, _| unconditional?(d) && !heredocs_in?(d.parameters) && descendants(d).none? { |x| bare_yield?(x, d) } }
      return false unless ps.all? { |p| p.requireds.all?(Prism::RequiredParameterNode) && p.posts.empty? && !p.rest.is_a?(Prism::ImplicitRestNode) && !p.keyword_rest.is_a?(Prism::ForwardingParameterNode) }
      return false unless ps.map { |p| p.requireds.size }.uniq.size == 1

      g.calls.all? { |c| convertible_call?(c, ps, chosen) }
    end

    # `&b` のほかにブロックを使うもの
    def bare_yield?(x, d)
      return true if x.is_a?(Prism::ForwardingSuperNode)

      (x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[block_given? binding local_variables proc lambda].include?(x.name) && x.block.nil?)) && enclosing(x, Prism::DefNode).equal?(d)
    end

    def convertible_call?(c, ps, chosen)
      return false if c.is_a?(Prism::CallNode) && OTHERS[c.name] && c.name != :new && c.receiver && !c.receiver.is_a?(Prism::SelfNode) && !c.receiver.is_a?(Prism::ConstantReadNode)
      return false if c.is_a?(Prism::ForwardingSuperNode) || builtin_target?(c) || heredocs_in?(c) || (c.is_a?(Prism::CallNode) && (c.attribute_write? || c.safe_navigation?))

      pos, kh = call_args(c)
      n = ps[0].requireds.size
      # 引数の数が合わなければ、例外のメッセージの数が変わる
      return false if pos.first(n + 1).any?(Prism::SplatNode) || pos.any?(Prism::ForwardingArgumentsNode) || pos.size < n || ps.any? { |p| p.rest.nil? && (pos.size + (hash_argument?(kh, p) ? 1 : 0) > n + p.optionals.size || pos.any?(Prism::SplatNode)) }

      b = c.block
      case b
      when nil then !c.is_a?(Prism::SuperNode) || chosen.any? { |g| g.defs.any? { |d, _| d.equal?(enclosing(c, Prism::DefNode)) } }
      when Prism::BlockNode then !jumps?(b.body, Prism::BreakNode, Prism::RedoNode)
      else !b.expression.nil? && !rebinds_block?(c) && (!unknown_block?(c) || checkable?(c, pos.size > n || !kh.nil?))
      end
    end

    # 値を調べる関数を通せるか。Proc は引数の列の途中に入るので、後ろの引数より先に評価されてよいときだけ
    def checkable?(c, followed) = !followed && (made_block?(c) || uses_plain_values?(c))

    # 前の段が、もう Proc か nil にした値か（BlockArgumentPass）
    def made_block?(c) = c.block.is_a?(Prism::BlockArgumentNode) && (e = c.block.expression).is_a?(Prism::CallNode) && e.receiver.nil? && e.name.to_s == BlockArgumentPass::VALUE

    # 自作の to_proc を持つ値などがないか。`v.to_proc` と呼ぶだけの文面はよい
    def uses_plain_values?(c) = !c.block.expression.is_a?(Prism::SymbolNode) && !helpers_redefined? && !code.match?(/(?<!\.)\b(?:to_proc|method_missing|BasicObject)\b/n) && (method_names & %i[class is_a? nil?]).empty?

    # `C.f(b = proc { … }, &b)` のように、引数が、ブロックに渡す変数を書き換えるか
    def rebinds_block?(c)
      names = descendants(c.block.expression).grep(Prism::LocalVariableReadNode).map(&:name)
      !names.empty? && !c.arguments.nil? && descendants(c.arguments).any? { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)/) && names.include?(x.name) }
    end

    # キーワード引数のない def に渡すキーワードは、Hash を1つ渡すのと同じ（`**h` は、h が空なら何も渡さない）
    def hash_argument?(kh, p) = !kh.nil? && p.keywords.empty? && p.keyword_rest.nil?

    # e が Proc か nil か。Symbol や Method は、to_proc で別の値になる
    def proc_value?(e)
      e = unwrap(e)
      return true if e.is_a?(Prism::LambdaNode) || proc_maker?(e)
      return false unless e.is_a?(Prism::LocalVariableReadNode)

      ns = variables[scope_of(e)][e.name].grep_v(Prism::LocalVariableReadNode)
      ns.all? { |w| w.is_a?(Prism::BlockParameterNode) || (w.is_a?(Prism::LocalVariableWriteNode) && proc_value?(w.value)) }
    end

    def def_text(d)
      p = d.parameters
      rebuilt_def(d, [*p.requireds.map { text(_1) }, p.block.name.to_s, *[*p.optionals, p.rest, *p.keywords, p.keyword_rest].compact.map { text(_1) }], [])
    end

    def call_text(c, front)
      as = c.arguments&.arguments || []
      b = c.block
      given = case b
              when nil then c.is_a?(Prism::SuperNode) ? enclosing(c, Prism::DefNode).parameters.block.name.to_s : "nil"
              when Prism::BlockNode then "proc #{text(b)}"
              else unknown_block?(c) && !made_block?(c) ? "#{PREFIX}block_value(#{text(b.expression)})" : text(b.expression)
              end
      "#{head_text(c, c.is_a?(Prism::CallNode) ? c.receiver : nil)}(#{[*as.first(front).map { text(_1) }, given, *as.drop(front).map { text(_1) }].join(", ")})"
    end
  end

  # 後ろに必須の引数を持つ `def m(a, b = 1, *r, z)` を、`def m(*t)` と本体の先頭の代入に直す。分解する引数 `def m((a, b))` も、
  # 名前だけの引数と代入に直す。呼び出しの側は変えないので、受け手のクラスが文面から決まらない呼び出しでもよい。
  class PostPass < Pass
    include Scopes

    private

    def plan
      ds = @nodes.grep(Prism::DefNode).select { |d| d.parameters && (!d.parameters.posts.empty? || d.parameters.requireds.any?(Prism::MultiTargetNode)) }
      return if ds.empty? || helpers_redefined? || asks_shape? || code.match?(/\b(?:binding|local_variables|ruby2_keywords|to_ary)\b|\.args\b/n)

      calls = @nodes.of(Prism::CallNode, Prism::SuperNode).select { |n| n.respond_to?(:arguments) && (n.is_a?(Prism::CallNode) || n.is_a?(Prism::SuperNode)) }
      ds.each do |d|
        next unless plain?(d) && calls.none? { |c| miscounted?(c) && (!c.is_a?(Prism::CallNode) || c.name == d.name || c.name == :new) }

        list, pre = d.parameters.posts.empty? ? destructured(d.parameters) : gathered(d.parameters)
        @edits[d] = -> { rebuilt_def(d, list, pre.map { |s| s.is_a?(Proc) ? instance_exec(&s) : s }) }
      end
    end

    def plain?(d)
      p = d.parameters
      return false if d.body.nil? || d.body.is_a?(Prism::BeginNode) || heredocs_in?(p) || !p.keywords.empty? || p.keyword_rest || p.rest.is_a?(Prism::ImplicitRestNode)

      names = descendants(p).select { |x| PARAMETERS.any? { x.is_a?(_1) } && x.name }.map(&:name)
      return false if names.uniq.size != names.size
      # 分解した中身は、既定値の式を評価した後に入る
      split = (p.requireds + p.posts).grep(Prism::MultiTargetNode).flat_map { |m| descendants(m).grep(Prism::RequiredParameterNode).map(&:name) }
      return false if p.optionals.any? { |o| descendants(o.value).any? { |x| x.is_a?(Prism::LocalVariableReadNode) && split.include?(x.name) } }

      # `*t` を持つメソッドには、ブロックを渡せない
      descendants(d).none? { |x| x.is_a?(Prism::ForwardingSuperNode) || (!p.posts.empty? && (x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.name == :block_given?))) } && (p.posts.empty? || p.block.nil?)
    end

    def destructured(p)
      pre = []
      list = p.requireds.map { |x| x.is_a?(Prism::MultiTargetNode) ? temp.tap { |t| pre.concat(parts(x, t)) } : text(x) }
      [list + [*p.optionals, p.rest, p.block].compact.map { text(_1) }, pre]
    end

    def gathered(p)
      t = temp
      lead, opts, posts = p.requireds.size, p.optionals.size, p.posts.size
      need = lead + posts
      wrong = p.rest ? "#{t}.size < #{need}" : opts.zero? ? "#{t}.size != #{need}" : "#{t}.size < #{need} || #{t}.size > #{need + opts}"
      pre = ["raise(ArgumentError, \"wrong number of arguments (given \#{#{t}.size}, expected #{p.rest ? "#{need}+" : [need, need + opts].uniq.join("..")})\") if #{wrong}"]
      late = []
      put = ->(x, v) { x.is_a?(Prism::MultiTargetNode) ? late.concat(parts(x, v)) : pre << "#{x.name} = #{v}" }
      p.requireds.each_with_index { |x, i| put.(x, "#{t}[#{i}]") }
      p.posts.each_with_index { |x, i| put.(x, "#{t}[#{t}.size - #{posts - i}]") }
      pre << "#{p.rest.name} = #{t}.size > #{need + opts} ? #{t}.drop(#{lead + opts}).take(#{t}.size - #{need + opts}) : []" if p.rest&.name
      p.optionals.each_with_index { |o, i| pre << -> { "#{o.name} = #{t}.size > #{need + i} ? #{t}[#{lead + i}] : (#{text(o.value)})" } }
      [["*#{t}"], pre + late]
    end

    # 分解する引数 m に値 v を入れる文
    def parts(m, v)
      w, t = temp, temp
      a, z = m.lefts.size, m.rights.size
      out = ["#{w} = #{v}", "#{t} = #{w}.is_a?(Array) ? #{w} : [#{w}]"]
      put = ->(x, e) { x.is_a?(Prism::MultiTargetNode) ? out.concat(parts(x, e)) : out << "#{x.name} = #{e}" }
      m.lefts.each_with_index { |x, i| put.(x, "#{t}[#{i}]") }
      m.rights.each_with_index { |x, i| put.(x, "#{t}[(#{t}.size > #{a + z} ? #{t}.size - #{z} : #{a}) + #{i}]") }
      r = m.rest.is_a?(Prism::SplatNode) ? m.rest.expression : nil
      out << "#{r.name} = #{z.zero? ? "#{t}.drop(#{a})" : "#{t}.size > #{a + z} ? #{t}.drop(#{a}).take(#{t}.size - #{a + z}) : []"}" if r
      out
    end
  end
end
