# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

# `Hash.new { |h, k| … }`、`public_send`、`method(:f)` の書き換え（docs/decisions/2026-12-24-helper-methods.md）
module SourceRewrite
  # `Hash.new { |h, k| … }`。意味論の Hash は、既定値は持つが、既定値を作るブロックは持たない。
  # ブロックを入れた目印のオブジェクトを既定値にし、`h[k]` を、目印が返ったらブロックを呼ぶ `__sr_at(h, k)` にする
  # （docs/decisions/2026-12-24-helper-methods.md）。`h.default_proc = f` も同じ目印を既定値にし、`h.default_proc` と `h.default` は
  # 目印の中身を見る（docs/decisions/2026-12-24-big-integer-rescue.md）。
  class DefaultProcPass < Pass
    include Prelude
    include OneLine

    MARK = "Default#{PREFIX}proc"
    DEFAULTS = %w[default default= default_proc default_proc=].freeze
    # 既定値を、`h[k]` のほかの書き方で読むもの
    HIDDEN = /:(?:dig|default|values_at|default_proc)=?(?!\w)|\bMarshal\b|\bObjectSpace\b|%[<{]|:\[\]|"\[\]"|\.\s*\[\]|\bBasicObject\b|\bis_a\?\s*=/n
    INDEXES = [Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode].freeze

    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Hash && n.block.is_a?(Prism::BlockNode) && options_only?(n) }
      sets = @nodes.grep(Prism::CallNode).select { |n| n.name == :default_proc= && n.receiver && !n.safe_navigation? && n.arguments&.arguments&.size == 1 }
      # 値にした Hash のクラスの new も、ブロックを渡されうる（`__sr_h.default_proc = b` は library_sources/block_calls.rb の `Hash.new(&b)`）
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :new && n.block && n.receiver.is_a?(Prism::LocalVariableReadNode) } && code.match?(/(?<!__sr_h\.)\bdefault_proc\b/n)
      return if (news.empty? && sets.empty?) || helpers_redefined? || code.match?(HIDDEN) || @nodes.any? { |n| hides_default?(n) }

      @closed = news.to_h { |n| [n, closed_text(n)] }.compact.compare_by_identity
      news.each { |n| @edits[n] = -> { "Hash.new(#{PREFIX}default(#{proc_text(n)}))" } }
      @asked = []
      @nodes.each { |n| index(n) || reader(n) || handed(n) }
      # Hash から作った Proc の parameters は `[[:req]]`。下の lambda では引数の名前が見える
      raise GiveUp if @asked.intersect?(%i[block to_proc]) && code.match?(/\bparameters\b/n)

      prepend_definitions do
        "class #{MARK}; attr_accessor :f; end; def #{PREFIX}default(f); d = #{MARK}.new; d.f = f; d; end; " \
          "def #{PREFIX}at(h, k); v = h[k]; v.is_a?(#{MARK}) ? v.f.call(h, k) : v; end; #{@asked.uniq.map { |k| READERS[k] }.join}#{@closed.values.map { |name, body| " def #{name}(); #{body}; end;" }.join}"
      end
    end

    # 既定値を読み書きする、`h[k]` のほかの書き方の関数。目印を見せずに、CRuby と同じ値を返す
    READERS = {
      default: "def #{PREFIX}default_of(h); v = h.default; v.is_a?(#{MARK}) ? nil : v; end; ",
      default_for: "def #{PREFIX}default_for(h, k); v = h.default(k); v.is_a?(#{MARK}) ? v.f.call(h, k) : v; end; ",
      block: "def #{PREFIX}hash_block(h) = h.is_a?(Hash) ? lambda { |k| #{PREFIX}at(h, k) } : h; ",
      to_proc: "def #{PREFIX}hash_proc(h); h.is_a?(Hash) ? lambda { |k| #{PREFIX}at(h, k) } : h.to_proc; end; ",
      default_proc: "def #{PREFIX}default_proc(h); v = h.default; v.is_a?(#{MARK}) ? v.f : h.default_proc; end; ",
      # 引数を2つ受け取れない lambda（TypeError）や、Proc でないものは、もとの `default_proc=` に任せる。Method の代わりの
      # lambda（MANY）は、値を2つ受け取れるかがわからない
      set_proc: "def #{PREFIX}set_proc(h, f); " \
                "#{PREFIX}out_of_model(\"Hash#default_proc= with a lambda that takes any number of arguments\") if f.is_a?(Proc) && f.lambda? && f.arity == -1; " \
                "f.is_a?(Proc) && (!f.lambda? || f.arity == 2 || (f.arity < 0 && f.arity > -4)) ? h.default = #{PREFIX}default(f) : h.default_proc = f; f; end; ",
      values_at: "def #{PREFIX}values_at(h, ks); ks.map { |k| #{PREFIX}at(h, k) }; end; ",
      dig: "def #{PREFIX}dig(h, ks); first = true; ks.each { |k| return nil if h.nil? && !first; " \
           "raise(TypeError, \"\#{h.class} does not have #dig method\") if !first && (h.is_a?(Integer) || h.is_a?(Float) || h.is_a?(String) || h.is_a?(Symbol) || h.is_a?(TrueClass) || h.is_a?(FalseClass)); " \
           "h = h.is_a?(Hash) ? #{PREFIX}at(h, k) : h.dig(k); first = false }; h; end; "
    }.freeze

    # `&h`
    def handed(n)
      return unless n.is_a?(Prism::BlockArgumentNode) && !(e = n.expression).nil?
      return if [Prism::SymbolNode, Prism::LambdaNode, Prism::CallNode, Prism::HashNode].any? { e.is_a?(_1) } || proc_name?(e)
      raise GiveUp if heredocs_in?(n)

      @asked << :block
      @edits[n] = -> { "&#{PREFIX}hash_block(#{text(e)})" }
    end

    def reader(n)
      return unless n.is_a?(Prism::CallNode) && n.receiver
      # values_at は、渡されたブロックを使わない。`&f` の f は、キーを計算した後に読む
      unused = n.name == :values_at && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression && block_value?(n.block.expression) && !method_names.include?(:values_at) ? n.block.expression : nil
      if n.safe_navigation? || (n.block && unused.nil?) || heredocs_in?(n)
        # 書き換えられない読み取りには、目印が見えてしまう
        raise GiveUp if %i[default default_proc dig values_at].include?(n.name)

        return
      end

      as = n.arguments&.arguments || []
      plain = as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { a.is_a?(_1) } }
      call = lambda do |key, name, *rest|
        @asked << key
        @edits[n] = -> { "#{PREFIX}#{name}(#{[text(n.receiver), *rest.map(&:call)].join(", ")})" }
      end
      case n.name
      when :default then as.empty? ? call.(:default, :default_of) : (call.(:default_for, :default_for, -> { text(as[0]) }) if plain && as.size == 1)
      when :to_proc then call.(:to_proc, :hash_proc) if as.empty?
      when :default_proc then call.(:default_proc, :default_proc) if as.empty?
      when :default_proc= then as[0].is_a?(Prism::ArrayNode) ? raise(GiveUp) : call.(:set_proc, :set_proc, -> { "(#{text(as[0])})" })
      # 自作の dig には、残りのキーをまとめて渡すことになる
      when :dig then plain && @nodes.grep(Prism::DefNode).none? { |d| d.name == :dig } && !as.empty? ? call.(:dig, :dig, -> { "[#{as.map { text(_1) }.join(", ")}]" }) : raise(GiveUp)
      when :values_at
        raise GiveUp unless plain

        @asked << :values_at
        xs = temp
        ks = as.map { temp }
        @edits[n] = lambda do
          "(#{xs} = #{text(n.receiver)}; #{as.zip(ks).map { |a, k| "#{k} = #{text(a)}; " }.join}#{"#{text(unused)}; " if unused}#{xs}.is_a?(Hash) ? #{PREFIX}values_at(#{xs}, [#{ks.join(", ")}]) : #{xs}.values_at(#{ks.join(", ")}))"
        end
      when :sub, :sub!, :gsub, :gsub!
        return unless as.size == 2 && !string?(as[1])
        raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name }

        s, r, h = temp, temp, temp
        m = temp
        @edits[n] = -> { "(#{s} = #{text(n.receiver)}; #{r} = #{text(as[0])}; #{h} = #{text(as[1])}; #{h}.is_a?(Hash) ? #{s}.#{n.name}(#{r}) { |#{m}| #{PREFIX}at(#{h}, #{m}).to_s } : #{s}.#{n.name}(#{r}, #{h}))" }
      end
    end

    # `&e` に書いた e が、文面から nil か Proc か Symbol とわかるか（ほかの値なら TypeError になる）
    def block_value?(e)
      e = e.body.body.last while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode)
      [Prism::NilNode, Prism::SymbolNode, Prism::LambdaNode].any? { e.is_a?(_1) } || (e.is_a?(Prism::CallNode) && (e.name == :"#{PREFIX}block_check" || (%i[proc lambda].include?(e.name) && e.receiver.nil? && e.block.is_a?(Prism::BlockNode) && !method_names.include?(e.name))))
    end

    def options_only?(n) = (n.arguments&.arguments || []).all? { |a| a.is_a?(Prism::KeywordHashNode) && a.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "capacity" && read_only?(e.value) } }

    def hides_default?(n)
      case n
      # 名前だけで渡すもの・自作のもの
      when Prism::SymbolNode then DEFAULTS.include?(n.unescaped)
      when Prism::DefNode then DEFAULTS.include?(n.name.to_s) || %i[[] is_a? call].include?(n.name) && ((o = owner_class(n)).nil? || CORE_NAMES.include?(o.name))
      when Prism::CallTargetNode then DEFAULTS.include?(n.name.to_s)
      when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then DEFAULTS.include?(n.read_name.to_s)
      when Prism::CallNode then default_hidden?(n)
      else false
      end
    end

    # `default` と `default_proc` を読み書きする呼び出しのうち、書き換えられないもの（受け手のないもの・`&.` など）
    def default_hidden?(n)
      return false unless DEFAULTS.include?(n.name.to_s)

      n.receiver.nil? || n.safe_navigation? || !n.block.nil? || (!n.name.end_with?("=") && !n.arguments.nil? && (n.name == :default_proc || key(n).nil?))
    end

    def string?(n) = n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode)

    # ブロックの引数か、proc を入れた変数
    def proc_name?(n)
      return false unless n.is_a?(Prism::LocalVariableReadNode)

      @nodes.grep(Prism::BlockParameterNode).any? { |x| x.name == n.name } &&
        @nodes.none? { |x| x.respond_to?(:name) && x.name == n.name && x.class.name.match?(/LocalVariable(?!Read)/) }
    end

    def proc_text(n) = @closed[n] ? "#{@closed[n][0]}()" : "proc #{text(n.block)}"

    # initialize の中のブロックで、まわりの変数も self も使わないものを、最初の文の前の def が作るようにした [名前, 本体]。
    # 意味論は、initialize の中で作る proc を扱わない
    def closed_text(n)
      return unless enclosing(n, Prism::DefNode)&.name == :initialize && closed?(n.block) && (line = one_line(n.block))

      [temp, "proc #{line}"]
    end

    def closed?(b)
      own = descendants(b).select { |x| x.respond_to?(:name) && x.class.name.match?(/Parameter|LocalVariable(?!Read)/) }.map(&:name)
      descendants(b).none? do |x|
        x.is_a?(Prism::SelfNode) || x.class.name.match?(/InstanceVariable|ClassVariable|Yield|Super|ReturnNode/) || (x.is_a?(Prism::CallNode) && x.receiver.nil?) ||
          (x.is_a?(Prism::LocalVariableReadNode) && !own.include?(x.name)) || index?(x)
      end
    end

    def index?(n) = (n.is_a?(Prism::CallNode) && n.name == :[] && n.opening_loc && !n.safe_navigation? || INDEXES.any? { |k| n.is_a?(k) }) && n.block.nil? && key(n) && maybe_hash?(n.receiver)

    def key(n)
      as = n.arguments&.arguments || []
      as[0] if as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode) && !as[0].is_a?(Prism::ForwardingArgumentsNode)
    end

    def maybe_hash?(r)
      case r
      when nil, Prism::SelfNode, Prism::ArrayNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::SymbolNode, Prism::LambdaNode then false
      when Prism::ConstantReadNode then !CORE_NAMES.include?(r.name) && !%i[ENV ARGV].include?(r.name) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == r.name }
      else true
      end
    end

    def index(n)
      return unless index?(n)
      return true if heredocs_in?(n)
      direct = sets_last_match?(key(n))
      return @edits[n] = -> { "#{PREFIX}at(#{text(n.receiver)}, #{key_text(n)})" } if n.is_a?(Prism::CallNode) && !direct

      @edits[n] = lambda do
        h, k = temp, temp
        now = "#{PREFIX}at(#{h}, #{k})"
        now = "(#{h}.is_a?(String) || #{h}.is_a?(Symbol) ? #{h}[#{k}] : #{now})" if direct
        next "(#{h} = (#{text(n.receiver)}); #{k} = #{key_text(n)}; #{now})" if n.is_a?(Prism::CallNode)

        write = "#{h}[#{k}] = "
        value = "(#{text(n.value)})"
        value = value[1..-2] if constant?(n.value)
        body = case n
               when Prism::IndexOperatorWriteNode then "#{write}#{now} #{n.binary_operator} #{value}"
               when Prism::IndexOrWriteNode then "#{now} || (#{write}#{value})"
               else "#{now} && (#{write}#{value})"
               end
        "(#{h} = (#{text(n.receiver)}); #{k} = #{key_text(n)}; #{body})"
      end
    end

    def key_text(n)
      k = key(n)
      constant?(k) || k.is_a?(Prism::LocalVariableReadNode) || k.is_a?(Prism::CallNode) ? text(k) : "(#{text(k)})"
    end
  end

  # `Set.new(xs) { |x| … }` を `Set.new(xs.map { |x| … })` にする（xs が nil なら空）
  class SetBlockPass < Pass
    ENUMERABLE = "#{PREFIX}out_of_model(\"Set.new of a value that is not Enumerable\")".freeze

    private

    def plan
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.name == :Set } || code.match?(/\bdef (?:map|nil\?|each_entry|hash|eql\?)(?!\w)/n)

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Set && n.block.is_a?(Prism::BlockNode) && !heredocs_in?(n)

        as = n.arguments&.arguments || []
        next unless as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode) && !breaks_out?(n.block.body)

        xs = temp
        @edits[n] = -> { "(#{xs} = #{text(as[0])}; #{xs}.nil? ? Set.new : #{xs}.is_a?(Enumerable) ? Set.new(#{xs}.map #{text(n.block)}) : #{ENUMERABLE})" }
      end
    end

    # このブロックから抜ける break があるか（Set.new の値になる）
    def breaks_out?(n)
      return false if n.nil? || [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { n.is_a?(_1) }

      n.is_a?(Prism::BreakNode) || n.compact_child_nodes.any? { breaks_out?(_1) }
    end
  end

  # `o.method(:f)` の書き換えが使う手続き
  module MethodNames
    private

    # v が f を（public で）持つかの式。組み込みの値のクラスは表で、ほかは respond_to? で調べる
    def has_text(v, f)
      return "true" if CoreMethods::OBJECT.include?(f.to_s) && !DispatchPass::PRIVATE.include?(f.to_sym)

      has, lacks = CoreMethods::VALUE_CLASSES.partition { |_, fs| fs.include?(f.to_s) }.map { |ks| ks.map { |k, _| "#{v}.is_a?(#{k})" }.join(" || ") }
      "(#{"#{has} || " unless has.empty?}#{"!(#{lacks}) && " unless lacks.empty?}#{v}.respond_to?(:#{f}))"
    end
  end

  # 名前で呼ぶ `o.public_send(:f, …)` と `o.method(:f)`。
  class DispatchPass < Pass
    include Prelude
    include MethodNames

    # send では呼べて public_send では呼べない、どのオブジェクトも持つ private のメソッド
    PRIVATE = (Kernel.private_instance_methods(false) + BasicObject.private_instance_methods(false)).sort.freeze
    NAME = /\A[a-z_]\w*[?!]?\z/
    SETTER = /\A[a-z_]\w*=\z/

    private

    def plan
      defs = @nodes.grep(Prism::DefNode)
      return if defs.any? { |d| %i[public_send send method respond_to? method_missing respond_to_missing?].include?(d.name) } || code.match?(/\b(?:private|protected|undef|undef_method|remove_method|instance_eval|class_eval|instance_exec|BasicObject|alias|alias_method)\b/n)

      @tops = tops = defs.select { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? && d.receiver.nil? }.map(&:name)
      hiding = @nodes.grep(Prism::CallNode).select { |c| c.name == :private_class_method }
      @hidden = hiding.flat_map { |c| descendants(c).filter_map { |x| x.is_a?(Prism::DefNode) ? x.name.to_s : literal_name(x) } }
      @nodes.grep(Prism::CallNode).each do |n|
        next if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n)

        as = n.arguments&.arguments || []
        case n.name
        when :public_send then public_call(n, as)
        when :method then method_object(n, as[0]) if as.size == 1 && n.block.nil?
        end
      end
      return unless @guarded

      # トップレベルの def も Object の private のメソッドになる
      hidden = (PRIVATE + tops + @hidden).uniq.join(" ")
      prepend_definitions { "def #{PREFIX}public(n); %w[#{hidden}].include?(n.to_s) ? #{PREFIX}out_of_model(\"public_send of a non-public method\") : n; end;" }
    end

    def literal_name(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped : nil

    def public_call(n, as)
      return if as.empty? || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::ForwardingArgumentsNode)

      name = literal_name(as[0])
      if name&.match?(SETTER) && !@hidden.include?(name) && !@tops.include?(name.to_sym)
        # 代入のメソッドは、`o.x = v` にすると、メソッドの返す値でなく v になる。可視性のない `__send__` と同じ（Socket は `send` を自分で持つ）
        @edits[n] = -> { render(n.location.start_offset, n.message_loc.start_offset, [n.receiver]) + "__send__".b + render(n.message_loc.end_offset, n.location.end_offset, [n.arguments, n.block].compact) }
      elsif name.nil?
        @guarded = true
        at, len = n.message_loc.start_offset, n.message_loc.length
        first, was = as[0], @edits[as[0]]
        @edits[first] = -> { "#{PREFIX}public(#{was ? instance_exec(&was) : inner(first)})" }
        @edits[n] = -> { render(n.location.start_offset, at, [n.receiver]) + "__send__".b + render(at + len, n.location.end_offset, [n.arguments, n.block].compact) }
      elsif name.match?(NAME) && !@hidden.include?(name)
        @edits[n] = lambda do
          args = as.drop(1).map { |a| text(a) }
          block = n.block.is_a?(Prism::BlockArgumentNode) ? (args << text(n.block)) && nil : n.block
          "#{named_receiver(n, name)}.#{name}(#{args.join(", ")})#{" #{text(block)}" if block}"
        end
      end
    end

    # `o.method(:f).call(…)` は `o.f(…)`。ほかの Method の値は MethodPass（source_rewrite_methods.rb）
    def method_object(n, a)
      name = literal_name(a) or return
      return unless name.match?(NAME)

      up = @parent[n]
      @edits[up] = -> { called_text(n, name, up) } if up.is_a?(Prism::CallNode) && up.name == :call && n.equal?(up.receiver) && !up.safe_navigation? && !heredocs_in?(up)
    end

    # メソッドがなければ、引数を読む前に NameError になる
    def called_text(n, name, call)
      rest = call.arguments || call.block ? render((call.message_loc || call.call_operator_loc).end_offset, call.location.end_offset, [call.arguments, call.block].compact) : ""
      return "#{text(n.receiver)}.#{name}#{rest}" if n.receiver.is_a?(Prism::ConstantReadNode) && function_holders(name.to_sym, n).include?(n.receiver.name) && plain_function?(name.to_sym, n)

      r = temp
      own = function_holders(name.to_sym, n).map { |k| "#{r}.equal?(#{k}) || " }.join if n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :class
      "(#{r} = (#{text(n.receiver)}); #{own}#{has_text(r, name)} || #{missing}; #{r}.#{name}#{rest})"
    end

    # クラスの関数 f が、クラスごとに、呼び出し n より前の本体に1度だけ書いてあるか（関数やブロックの中の def は、まだ動いていないかもしれない）
    def plain_function?(f, n)
      ds = @nodes.grep(Prism::DefNode).select { |d| d.name == f && singleton_def?(d) }
      ds.all? { |d| d.location.end_offset <= n.location.start_offset } && ds.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode)&.name }.tally.values.all?(1) &&
        ds.all? { |d| enclosing(d, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::IfNode, Prism::UnlessNode).nil? }
    end

    # クラスの関数 f（継承したものを含む）を持つ、このファイルのクラスの名前。n より前に書いたクラスだけ
    # （後のクラスは、n が動くときにまだないかもしれない）。`==` は定義し直せるので、呼ぶ側は `equal?` で比べる
    def function_holders(f, n)
      return [] if @nodes.grep(Prism::DefNode).any? { |d| d.name == :equal? }

      ks = @nodes.grep(Prism::ClassNode).select { _1.constant_path.is_a?(Prism::ConstantReadNode) }
      before = ks.select { _1.location.start_offset < n.location.start_offset }.map(&:name)
      out = @nodes.grep(Prism::DefNode).select { |d| d.name == f && singleton_def?(d) }.filter_map { |d| enclosing(d, Prism::ClassNode)&.name }
      loop do
        more = ks.select { |k| k.superclass.is_a?(Prism::ConstantReadNode) && out.include?(k.superclass.name) }.map(&:name) - out
        return out.uniq & before if more.empty?

        out += more
      end
    end

    def missing = "#{PREFIX}out_of_model(\"Object#method of a name that the object does not have\")"
  end
end
