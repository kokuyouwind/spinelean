# frozen_string_literal: true

require_relative "source_rewrite_made_names"
require_relative "source_rewrite_send_names"

module SourceRewrite
  # 名前が実行時に決まる呼び出し `o.send(m, …)`・`__send__`・`public_send` と、値としての `Symbol#to_proc`
  # （docs/decisions/2026-12-24-runtime-send.md）。
  #
  #   o.send(m, x) { … }   (r = o; m1 = m; s = 名前の String か nil; s == "f" ? r.f(x) { … } : s == "g" ? … : r.send(m1, x) { … })
  #
  # 名前の候補は、ファイルに書いてある Symbol・文字列と、式展開の形に合う def の名前。引数とブロックは、選んだ枝の中で1度だけ評価する。
  # 候補でない名前は、元の呼び出しのまま残す。枝の `(:__sr_arm; e)` は、e が読めないとき、その枝だけを意味論の対象外にする印
  # （harness/ast.rb）。
  class SendPass < Pass
    include Prelude
    include SendNames

    SENDS = %i[send __send__ public_send].freeze
    ARM = ":#{PREFIX}arm"
    NO_SYMBOL = "#{PREFIX}out_of_model(\"Symbol#to_proc of a name that is not in the source\")".freeze
    NAME = /\A[a-z_]\w*[?!]?\z/
    SETTER = /\A[a-z_]\w*=\z/
    OPERATORS = %w[+ - * / % ** == != < <= > >= <=> << >> & | ^ === =~].freeze
    # 受け手によらない、Kernel の関数
    KERNEL = %w[puts p print format sprintf Integer Float String Array raise rand].freeze
    # 呼び出す場所や、メソッドの一覧を見るもの。文面に足すと、ほかの書き換えが諦める
    REFLECTIVE = /\A(?:send|__\w+|public_send|(?:instance|class|module|define|undef|remove|alias|singleton|local|global|public|private|protected|const)_?\w*|eval|binding|methods?|extend|include|prepend|
                     require\w*|load|autoload\??|caller\w*|lambda|proc|loop|block_given\?|initialize\w*|to_enum|enum_for|catch|throw|fork|exec|exit!?|abort|system|spawn|trap|gets|readlines?|open|test|
                     at_exit|set_trace_func|trace_var|untrace_var|srand|sleep|warn|method_missing|respond_to_missing\?|to_proc|object_id|equal\?|parameters)\z/x
    # 受け手を書いて呼べない Kernel の関数のうち、上の KERNEL にないもの。select は、Array・Hash・Range にだけ呼ぶ（arm）
    PRIVATE = (Kernel.private_instance_methods(false).map(&:to_s) - KERNEL - %w[select]).freeze
    # メソッドの一覧や探し方、send の意味が、文面と違いうるもの
    GIVE_UP = /\b(?:BasicObject|(?:Simple)?Delegator|DelegateClass|\w*Socket|class_eval|module_eval|instance_methods)\b/n
    MAX_NAMES = 30
    MAX_LOOKUPS = 12
    MAX_TEXT = 40_000

    private

    def plan
      calls = @nodes.grep(Prism::CallNode)
      sites = calls.select { |n| SENDS.include?(n.name) && !n.safe_navigation? && !heredocs_in?(n) && dynamic?(n) }
      procs = calls.select { |n| to_proc?(n) }
      lookups = calls.select { |n| MethodPass::LOOKUPS.include?(n.name) && !n.safe_navigation? && !heredocs_in?(n) && n.block.nil? && n.arguments&.arguments&.size == 1 && dynamic?(n) }
      return if (sites.empty? && procs.empty? && lookups.empty?) || code.match?(GIVE_UP)

      collect_names
      size = 0
      sites.each do |n|
        next if @own.include?(n.name) || (nested = sites.any? { |o| !o.equal?(n) && inside?(n, o) })

        names = candidates(n)
        next if own_splat?(n, names)

        size += names.size * n.location.length
        next if size > MAX_TEXT

        dispatch(n, names) if names.any? || nested
      end
      lookups.each { |n| lookup(n) } unless @nodes.grep(Prism::DefNode).any? { |d| MethodPass::RESERVED.include?(d.name) }
      return if procs.empty? || @own.include?(:to_proc)

      facts, procs = procs.partition { |n| symbol_fact(n) }
      facts.each { |n| @edits[@parent[n]] = -> { (t = temp) && "((#{t} = (#{text(n.receiver)})).is_a?(Symbol) ? #{symbol_fact(n)} : #{t}.to_proc.#{@parent[n].name})" } }
      return if %i[equal? object_id frozen? parameters].any? { |f| @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::CallNode) && n.name == f && facts.none? { |x| @parent[x].equal?(n) }) || (n.is_a?(Prism::SymbolNode) && n.unescaped == f.to_s) } }

      symbol_procs(procs) unless procs.empty?
    end

    def inside?(n, o) = n.location.start_offset >= o.location.start_offset && n.location.end_offset <= o.location.end_offset

    # `o.send(m, *xs)` で、名前がどれもこのファイルのクラスのメソッドなら、元のまま意味論が読む（`*xs` の要素の数に限りがない）
    def own_splat?(n, names)
      n.block.nil? && !n.arguments.arguments[0].is_a?(Prism::SplatNode) && n.arguments.arguments.any?(Prism::SplatNode) &&
        names.all? { |s| (@members.include?(s) || @attrs.include?(s)) && !@tops.key?(s) }
    end

    # 名前の引数があって、その場では値が決まっていないか
    def dynamic?(n)
      a = n.arguments&.arguments&.first or return false
      return false if a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || n.arguments.arguments.any? { _1.is_a?(Prism::ForwardingArgumentsNode) }
      return false if a.is_a?(Prism::SplatNode) && a.expression.nil?

      !(a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) || (n.name == :public_send && n.receiver.nil?)
    end

    def to_proc?(n)
      n.name == :to_proc && n.receiver && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) &&
        !(n.receiver.is_a?(Prism::LambdaNode) || n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::HashNode))
    end

    def collect_names
      defs = @nodes.grep(Prism::DefNode)
      tops, members = defs.partition { |d| d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil? }
      @tops = tops.group_by { _1.name.to_s }
      @own = defs.map(&:name)
      attrs = @nodes.grep(Prism::CallNode).select { |c| c.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(c.name) }.flat_map do |c|
        (c.arguments&.arguments || []).grep(Prism::SymbolNode).flat_map { |s| { attr_reader: [s.unescaped], attr_writer: ["#{s.unescaped}="], attr_accessor: [s.unescaped, "#{s.unescaped}="] }[c.name] }
      end
      fields = @nodes.grep(Prism::CallNode).select { |c| c.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[c.name] == c.receiver.name }
                     .flat_map { |c| (c.arguments&.arguments || []).grep(Prism::SymbolNode).flat_map { |s| [s.unescaped, "#{s.unescaped}="] } }
      # 演算子は、alias で付けた名前も、このファイルのクラスのメソッドとして扱う（`(o[i] = v)` の形にすると、メソッドの値が返らない）
      renamed = @nodes.grep(Prism::AliasMethodNode).map(&:new_name) + @nodes.grep(Prism::CallNode).select { |c| c.name == :alias_method }.filter_map { |c| c.arguments&.arguments&.first }
      @members = members.map { _1.name.to_s } + renamed.select { |n| n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode) }.map(&:unescaped).select { |s| OPERATORS.include?(s) || s == "[]" || s == "[]=" }
      @attrs = attrs + fields
      @hidden = hidden_names
      core = CoreMethods::VALUE_CLASSES.values.flatten + CoreMethods::OBJECT
      @known = (core + @members + @attrs + @tops.keys + KERNEL).to_h { [_1, true] }
      @literals = literal = @nodes.of(Prism::SymbolNode, Prism::StringNode, Prism::ParenthesesNode, Prism::CallNode).filter_map { |n| folded(n) }.uniq
      made = @nodes.of(Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode, Prism::CallNode).select { |n| pattern?(n) }.flat_map { |n| matching(n) }
      # `method_missing(m, …)` が、受け取った名前をそのまま送るもの
      made += @nodes.grep(Prism::CallNode).select { |c| c.receiver && !c.receiver.is_a?(Prism::ConstantReadNode) }.map { _1.name.to_s }.uniq.grep(NAME) - @members if @own.include?(:method_missing)
      @names = usable((literal + made + MadeNames.of(@nodes, @known.keys)).uniq)
    end

    # private・protected にした（かもしれない）メソッドの名前と、Kernel の関数の別名
    def hidden_names
      calls = @nodes.grep(Prism::CallNode).select { |c| c.receiver.nil? && %i[private protected private_class_method].include?(c.name) }
      aliased_functions + calls.flat_map do |c|
        as = c.arguments&.arguments || []
        if as.empty?
          body = @parent[c]
          next [] unless body.is_a?(Prism::StatementsNode)

          body.body.drop(body.body.index { _1.equal?(c) } + 1).grep(Prism::DefNode).map { _1.name.to_s } +
            body.body.drop(body.body.index { _1.equal?(c) } + 1).grep(Prism::CallNode).flat_map { |a| descendants(a).grep(Prism::SymbolNode).flat_map { [_1.unescaped, "#{_1.unescaped}="] } }
        else
          as.flat_map { |a| descendants(a).filter_map { |x| x.is_a?(Prism::DefNode) ? x.name.to_s : (x.unescaped if x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode)) }.flat_map { [_1, "#{_1}="] } }
        end
      end
    end

    def aliased_functions
      @nodes.grep(Prism::AliasMethodNode).filter_map do |a|
        new, old = [a.new_name, a.old_name].map { folded(_1) }
        new if old && (KERNEL.include?(old) || PRIVATE.include?(old) || @tops.key?(old))
      end
    end

    # 文面で値の決まった文字列か Symbol
    def folded(n)
      case n
      when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? ? n.unescaped : nil
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? folded(n.body.body[0]) : nil
      when Prism::CallNode
        if n.name == :+ && n.arguments&.arguments&.size == 1 && n.receiver
          a, b = folded(n.receiver), folded(n.arguments.arguments[0])
          a && b && (a + b)
        elsif %i[to_sym to_s intern dup].include?(n.name) && n.arguments.nil? && n.receiver
          folded(n.receiver)
        end
      end
    end

    def pattern?(n) = n.is_a?(Prism::InterpolatedStringNode) || n.is_a?(Prism::InterpolatedSymbolNode) || (n.is_a?(Prism::CallNode) && n.name == :+ && !n.receiver.nil? && !folded(n))

    # 式展開と `+` でできる名前に合う、このファイルのメソッド
    def matching(n)
      parts = lambda do |x|
        case x
        when Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode then x.parts.map { |q| q.is_a?(Prism::StringNode) ? Regexp.escape(q.unescaped) : ".*" }.join
        when Prism::CallNode then x.name == :+ && x.receiver && x.arguments&.arguments&.size == 1 ? parts[x.receiver] + parts[x.arguments.arguments[0]] : ".*"
        else (s = folded(x)) ? Regexp.escape(s) : ".*"
        end
      end
      re = parts[n]
      return [] if re.gsub(".*", "").empty?

      (@members + @attrs + @tops.keys).grep(/\A#{re}\z/)
    end

    def usable(names) = names.select { |s| @known[s.delete_suffix("=")] || @known[s] || OPERATORS.include?(s) || s == "[]" || s == "[]=" }.reject { |s| s.match?(REFLECTIVE) || (PRIVATE.include?(s) && !@members.include?(s)) }.uniq

    def candidates(n)
      a = n.arguments.arguments[0]
      a = a.receiver while a.is_a?(Prism::CallNode) && %i[to_sym to_s intern].include?(a.name) && a.arguments.nil? && a.receiver
      names = if (s = folded(a)) then usable([s])
              elsif pattern?(a) then usable(matching(a))
              elsif (known = closed_names(a)) != :any && known.any? && usable(known.compact).size == known.compact.size then known.compact
              else @names
              end
      names.size > MAX_NAMES ? names.select { |s| @members.include?(s) || @attrs.include?(s) || @tops.key?(s) }.first(MAX_NAMES) : names
    end

    def dispatch(n, names)
      recv = n.receiver
      as = n.arguments.arguments
      main = (recv.nil? || recv.is_a?(Prism::SelfNode)) && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).nil?
      fixed = recv.nil? || recv.is_a?(Prism::SelfNode) ? "self" : (recv.slice.b if recv.is_a?(Prism::ConstantReadNode))
      @edits[n] = lambda do
        r = fixed || temp
        m, s = temp, temp
        if as[0].is_a?(Prism::SplatNode)
          all = temp
          args = ["*#{all}.drop(1)", *as.drop(1).map { |a| text(a) }]
          first = "#{all} = [#{text(as[0])}]; #{m} = #{all}[0]"
          rest = ["*#{all}", *as.drop(1).map { |a| text(a) }]
        else
          args = as.drop(1).map { |a| text(a) }
          first = "#{m} = (#{text(as[0])})"
          rest = [m, *args]
        end
        pass = n.block.is_a?(Prism::BlockArgumentNode) ? [text(n.block)] : []
        blk = n.block.is_a?(Prism::BlockNode) ? " #{text(n.block)}" : ""
        plain = as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } && n.block.nil?
        keyed = as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && n.block.nil? ? as[1].elements : nil
        arms = names.filter_map { |f| (e = keyed && f.match?(SETTER) ? keyed_setter(f, r, keyed, n.name == :public_send) : arm(f, r, args, pass, blk, plain, main, fixed == "self", n.name == :public_send) || (all && as.size == 1 && n.block.nil? && !main && splat_operator(f, r, all))) && "#{s} == #{f.dump} ? (#{ARM}; #{e}) : " }
        head = "#{"#{r} = (#{text(recv)}); " unless fixed}#{first}; #{s} = #{m}.is_a?(Symbol) ? #{m}.to_s : #{m}.is_a?(String) ? #{m} : nil"
        # 名前がどれも枝になったなら、残るのは nil と false だけ
        known = closed_names(as[0])
        if known != :any && plain && known.compact.sort == names.sort && names.size == arms.size
          other = "raise(TypeError, \"\#{#{m}.inspect} is not a symbol nor a string\")"
          next "(#{head}; #{arms.join}#{args.empty? ? other : "(#{args.join("; ")}; #{other})"})"
        end
        "(#{head}; #{arms.join}(#{ARM}; #{"#{r}." unless main}#{n.name}(#{[*rest, *pass].join(", ")})#{blk}))"
      end
    end

    # 名前が実行時に決まる `o.method(m)`・`K.instance_method(m)` を、候補の名前ごとの `o.method(:f)` にする。値を作るのは MethodPass
    def lookup(n)
      names = candidates(n).select { |f| f.match?(NAME) || f.match?(SETTER) || OPERATORS.include?(f) || f == "[]" || f == "[]=" }
      names = names.select { |f| @tops.key?(f) || KERNEL.include?(f) } if n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?
      # ファイルに書いてある、どのクラスにもない名前。CRuby は NameError にする
      unknown = unknown_names
      names += unknown if n.receiver && names.size + unknown.size <= MAX_LOOKUPS
      return if names.empty?

      fixed = n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::SelfNode)
      @edits[n] = lambda do
        r = n.receiver && (fixed ? text(n.receiver) : temp)
        m, s = temp, temp
        arms = names.map { |f| "#{s} == #{f.dump} ? (#{ARM}; #{"#{r}." if r}#{n.name}(:#{f.to_sym.inspect.delete_prefix(":")})) : " }.join
        "(#{"#{r} = (#{text(n.receiver)}); " if r && !fixed}#{m} = (#{text(n.arguments.arguments[0])}); #{s} = #{m}.is_a?(Symbol) ? #{m}.to_s : #{m}.is_a?(String) ? #{m} : nil; #{arms}#{PREFIX}out_of_model(\"Object#method of a name that is not in the source\"))"
      end
    end

    # 名前 f を呼ぶ式。元の `send` と違う動きになりうるなら nil
    def arm(f, r, args, pass, blk, plain, main, own_self, public)
      return nil if @hidden.include?(f) && (public || !own_self)

      # Kernel の関数は、キーワードを Hash 1つで受け取る
      args = args.map { |a| a.match?(/\A\w+: /) ? "{ #{a} }" : a } if %w[String Array Hash].include?(f) && !@tops.key?(f)
      call = "(#{[*args, *pass].join(", ")})#{blk}"
      if @tops.key?(f) || KERNEL.include?(f)
        return nil if public || @members.include?(f) || @attrs.include?(f) || (@tops.key?(f) && (@tops[f].size > 1 || (!main && uses_self?(@tops[f][0]))))

        # Array の find のように、同じ名前の組み込みのメソッドがある受け手には、そちらが動く
        ks = main ? [] : CoreMethods::VALUE_CLASSES.select { |_, ms| ms.include?(f) }.keys
        ks += CoreMethods::SELF_CLASSES.slice("Enumerable", "Comparable").select { |k, ms| ms.include?(f) && code.match?(/\b(?:#{k}|Struct)\b/n) }.keys unless main
        return ks.empty? ? "#{f}#{call}" : "(#{ks.map { |k| "#{r}.is_a?(#{k})" }.join(" || ")} ? #{r}.#{f}#{call} : #{f}#{call})"
      end
      return nil if main

      case f
      when "[]" then plain ? "#{r}[#{args.join(", ")}]" : nil
      when "[]=" then plain && args.size == 2 && !@members.include?(f) ? "(#{r}[#{sent_index(args[0])}] = #{args[1]})" : nil
      when *OPERATORS then plain && args.size == 1 && !unread_operator?(f) ? "(#{r} #{f} (#{args[0]}))" : nil
      when SETTER
        # 自分で定義した `x=` を send で呼ぶと、代入の式と違って、メソッドの値が返る
        if @members.include?(f) then plain && args.size == 1 ? "#{r}.__send__(#{f.to_sym.inspect}, #{args[0]})" : nil
        elsif plain && args.size == 1 && @attrs.include?(f) then "(#{r}.#{f.delete_suffix("=")} = #{args[0]})"
        end
      when "select" then @members.include?(f) ? nil : "(#{%w[Array Hash Range].map { |c| "#{r}.is_a?(#{c})" }.join(" || ")} ? #{r}.#{f}#{call} : #{PREFIX}out_of_model(\"a send of select to a value that is not an Array, Hash or Range\"))"
      when NAME then f == "itself" && args.empty? && !@members.include?(f) ? r : "#{r}.#{f}#{call}"
      end
    end

    # 代入のメソッドはキーワードを取れないので、`o.send(:x=, **h)` の h は、Hash 1つの引数になる
    def keyed_setter(f, r, elements, public)
      return if @hidden.include?(f) && public || !@members.include?(f) && !@attrs.include?(f)

      h = temp
      given = arm(f, r, [h], [], "", true, false, false, public) or return
      "(#{h} = #{hash_text(elements)}; #{h}.empty? ? raise(ArgumentError, \"wrong number of arguments (given 0, expected 1)\") : #{given})"
    end

    # ファイルのクラスが定義していると、演算子の式が、そのメソッドを呼ぶのと同じにならないもの
    def unread_operator?(f) = @members.include?(f) && %w[!= === =~].include?(f)

    # `o.send(*xs)` の、名前が演算子の枝。組み込みの演算子の引数は1つ
    def splat_operator(f, r, all)
      return if unread_operator?(f) || !OPERATORS.include?(f)

      "(#{all}.size == 2 ? #{r} #{f} (#{all}[1]) : raise(ArgumentError, \"wrong number of arguments (given \#{#{all}.size - 1}, expected 1)\"))"
    end

    def uses_self?(d) = descendants(d).any? { |x| x.is_a?(Prism::SelfNode) || x.is_a?(Prism::InstanceVariableReadNode) || x.is_a?(Prism::InstanceVariableWriteNode) }

    # `k.to_proc.arity`・`k.to_proc.lambda?` の、k が Symbol のときの値
    def symbol_fact(n)
      up = @parent[n]
      return unless up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.arguments.nil? && up.block.nil? && !up.safe_navigation?

      { arity: "-2", lambda?: "true" }[up.name]
    end

    # 意味論が読む形に直せる、`to_proc` した Symbol の使い方か
    def self.symbol_proc?(n, parent)
      return false unless n.is_a?(Prism::CallNode) && n.name == :to_proc && n.receiver && n.arguments.nil? && n.block.nil?

      up = parent[n]
      up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && %i[call === [] arity lambda?].include?(up.name) || !n.receiver.is_a?(Prism::SymbolNode)
    end

    # `&f` の f が `->(x) { x.sym }` のときと Symbol のときで、結果が違いうるもの（値を2つ渡すか、Hash で配列の分け方が違う）
    PAIRS = %i[inject reduce each_with_index each_with_object sort sort! min max minmax merge merge! update to_h select reject filter select! reject! filter! keep_if delete_if chunk_while slice_when
               define_method].freeze

    # Method の値もあるファイルの、値をいくつ渡されるかわからない to_proc を読まないか（SendStrictPass）
    def strict? = false

    # `k.to_proc` は、k が Symbol なら、その名前を呼ぶ lambda。引数の数は決まっていないので、呼ぶ所の形ごとに読む
    def symbol_procs(sites)
      # `:f.to_proc.call(x, a) { … }` は `x.f(a) { … }`
      blocks, sites = sites.partition { |n| (up = @parent[n]).is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.name == :call && up.block.is_a?(Prism::BlockNode) && !up.safe_navigation? && !heredocs_in?(up) && n.receiver.is_a?(Prism::SymbolNode) && n.receiver.unescaped.match?(NAME) && still_receiver?(up) }
      blocks.each do |n|
        up = @parent[n]
        @edits[up] = -> { x, *as = up.arguments.arguments.map { |a| text(a) }; "(#{x}).#{n.receiver.unescaped}(#{as.join(", ")}) #{text(up.block)}" }
      end
      calls, values = sites.partition { |n| (up = @parent[n]).is_a?(Prism::CallNode) && up.name == :call && n.equal?(up.receiver) && !up.safe_navigation? && up.arguments && !up.block.is_a?(Prism::BlockNode) && !heredocs_in?(up) }
      calls.each { |n| symbol_call(@parent[n], n) }
      passed, values = values.partition { |n| @parent[n].is_a?(Prism::BlockArgumentNode) }
      # nil.to_proc だけは、`&nil` と違って例外になる
      passed.each { |n| @edits[n] = n.receiver.is_a?(Prism::SymbolNode) ? -> { text(n.receiver) } : -> { (t = temp) && "(#{t} = (#{text(n.receiver)}); #{t}.nil? ? raise(NoMethodError, \"undefined method 'to_proc' for nil\") : #{t})" } }
      # `method(:f).to_proc` は MethodPass が読む
      values = values.reject { |n| n.receiver.is_a?(Prism::CallNode) && %i[method instance_method public_method singleton_method].include?(n.receiver.name) }
      # この段が作る lambda は、値1つから3つで呼ぶ形しか表せない。ブロックつきで呼ばれるか、instance_exec に渡るかもしれないなら、`to_proc` のまま残す
      return if values.empty? || handed_blocks? || @nodes.grep(Prism::CallNode).any? { |n| n.name == :instance_exec && n.block.is_a?(Prism::BlockArgumentNode) }

      shown = code.match?(/\b(?:arity|curry)\b/n)
      one = !shown && one_value_calls?
      # 引数の形を聞くファイルでは、Method かもしれない値の to_proc も MethodPass に任せる。`any?(k)` などの k になりうる Proc があると、
      # いくつもの値を受け取る形を PackedProcPass が読む形にできない
      return if !one && (strict? || shown || @nodes.grep(Prism::CallNode).any? { |n| PackedProcPass::MATCHERS.include?(n.name) && n.arguments }) && code.match?(/\b(?:\w+_)?method\b/n) && !code.include?(BlockArgumentPass::VALUE)

      return if symbol_arms("s", "x", [], unknown: false).empty?

      # 値をいくつ渡されるかわからなければ、1つから3つまでを分ける。`arity` を聞くファイルでは、CRuby と同じ -2 になる形にする。
      # その形は、値を渡さない呼び出しの message が違うので、あれば読まない
      return if shown && (empty_calls? || @nodes.grep(Prism::SymbolNode).any? { |n| n.unescaped == "arity" })

      x, r = shown ? ["x", ->(i) { "r[#{i}]" }] : ["r[0]", ->(i) { "r[#{i + 1}]" }]
      few = (0..2).map { |n| "(#{symbol_arms("s", x, Array.new(n, &r))}#{no_symbol("s", x, Array.new(n, &r))})" }
      many = "#{PREFIX}out_of_model(\"Symbol#to_proc with many arguments\")"
      body = if one then "|x| #{symbol_arms("s", "x", [])}#{no_symbol("s", "x", [])}"
             elsif shown then "|x, *r| r.empty? ? #{few[0]} : r.size == 1 ? #{few[1]} : r.size == 2 ? #{few[2]} : #{many}"
             else "|*r| r.size == 1 ? #{few[0]} : r.size == 2 ? #{few[1]} : r.size == 3 ? #{few[2]} : r.empty? ? raise(ArgumentError, \"no receiver given\") : #{many}"
             end

      values.each { |n| @edits[n] = -> { "#{PREFIX}to_proc(#{text(n.receiver)})" } }
      prepend_definitions do
        # 値を配列で受け取る proc に直せるように（PackedProcPass）、`v.to_proc` を残さない
        other = one ? "v.to_proc" : "v.is_a?(Proc) ? v : v.is_a?(Hash) ? lambda { |k| v[k] } : #{"v.is_a?(Method) ? lambda { |*r| v.call(*r) } : " unless handed_blocks?}#{PREFIX}out_of_model(\"to_proc of a value that is not a Symbol, Proc, Hash or Method\")"
        @made_procs = true
        "def #{PREFIX}to_proc(v); v.is_a?(Symbol) ? #{PREFIX}symbol_proc(v.to_s) : #{other}; end; " \
          "def #{PREFIX}symbol_proc(s); lambda { #{body} }; end;"
      end
    end

    # Proc かもしれない値をブロックつきで呼ぶか。Method の代わりの lambda は、ブロックを受け取らない
    def handed_blocks? = @nodes.grep(Prism::CallNode).any? { |n| n.receiver && n.block && %i[call [] yield ===].include?(n.name) }

    # 1つ目の引数が、受け手として書けるか
    def still_receiver?(call) = call.arguments&.arguments&.first.then { |a| a && ![Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].include?(a.class) }

    # 文面にない名前は、動かすときの名前のまま送る。断られるかもしれないメソッド（private）のあるファイルでは送らない
    def no_symbol(s, x, args)
      return NO_SYMBOL if code.match?(/\b(?:private|protected|private_class_method|module_function|method_missing)\b/n) || @own.include?(:__send__) || handed_blocks?

      # トップレベルの def と initialize は private で、`Symbol#to_proc` では呼べない
      hidden = top_defs.any? || code.match?(/[:"']initialize\b/n)
      "(#{ARM}; #{x}.__send__(#{[(":public_send" if hidden), s, *args].compact.join(", ")}))"
    end

    # `x.map` のようにブロックなしで Enumerator を作る名前と、`x.any?(y)` は、候補にしない（あるだけで PackedProcPass が諦める）
    def symbol_arms(s, x, args, plain: true, unknown: true)
      @names.reject { |f| (ProcPass::MAKERS + (args.any? ? PackedProcPass::MATCHERS : [])).include?(f.to_sym) && !@members.include?(f) }.filter_map { |f| (e = arm(f, x, args, [], "", plain, false, false, true)) && "#{s} == #{f.dump} ? (#{ARM}; #{e}) : " }.join + (unknown ? unknown_arms(s, x, args) : "")
    end

    # ファイルに書いてあって、組み込みのクラスにもこのファイルにもない名前。CRuby は NoMethodError にする
    def unknown_arms(s, x, args)
      # 組み込みのクラスの継承を読む段（CorePass）は、文面に `.class` があると諦める
      return "" if @own.include?(:method_missing) || code.match?(/\bclass\s+\w+\s*<\s*(?:Array|Hash|String)\b/n) || code.match?(/\.(?:receiver|args)\b/n) || args.any? { |a| a.start_with?("*") }

      # 引数は、例外より先に計算する
      first = args.all?(/\A\w+\z/) ? "" : "[#{args.join(", ")}]; "
      unknown_names.first(MAX_LOOKUPS).map do |f|
        "#{s} == #{f.dump} ? (#{ARM}; #{first}\"\#{#{x}.class}\" == \"Class\" || \"\#{#{x}.class}\" == \"Module\" ? #{PREFIX}out_of_model(\"NoMethodError of a method of a class\") : raise(NoMethodError, \"undefined method '#{f}' for \#{#{x}.nil? ? \"nil\" : true == #{x} ? \"true\" : false == #{x} ? \"false\" : \"an instance of \#{#{x}.class}\"}\")) : "
      end.join
    end

    def unknown_names = @literals.reject { |f| SourceRewrite.core_names[f] || @known[f] || @known[f.delete_suffix("=")] || f.match?(REFLECTIVE) || PRIVATE.include?(f) }.grep(NAME)

    # 文面から Symbol とわかる値か。ほかの値では、足した枝の `.class` を見て PackedProcPass が諦める
    def made_symbol?(e) = e.is_a?(Prism::SymbolNode) || (e.is_a?(Prism::CallNode) && %i[to_sym intern].include?(e.name))

    # `k.to_proc.call(x, y)` は、k が Symbol なら `x.k(y)`
    def symbol_call(call, n)
      as = call.arguments.arguments
      return if as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || as[0].is_a?(Prism::ForwardingArgumentsNode) || call.block

      @edits[call] = lambda do
        k, x = temp, temp
        args = as.drop(1).map { |a| text(a) }
        plain = as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
        "(#{k} = (#{text(n.receiver)}); #{x} = (#{text(as[0])}); #{k}.is_a?(Symbol) ? (#{symbol_arms("#{k}.to_s", x, args, plain:, unknown: made_symbol?(n.receiver))}#{no_symbol(k, x, args)}) : #{@made_procs ? "#{PREFIX}to_proc(#{k})" : "#{k}.to_proc"}.call(#{[x, *args].join(", ")}))"
      end
    end

    # 値を渡さないかもしれない Proc の呼び出しがあるか
    def empty_calls?
      @nodes.of(Prism::CallNode, Prism::YieldNode).any? do |c|
        next false unless (c.is_a?(Prism::CallNode) && c.receiver && %i[call yield === []].include?(c.name)) || c.is_a?(Prism::YieldNode)

        (c.arguments&.arguments || []).all?(Prism::SplatNode)
      end
    end

    # このファイルの Proc の呼び出しが、値を1つずつ渡すものだけか
    def one_value_calls?
      @nodes.grep(Prism::CallNode).all? do |c|
        as = c.arguments&.arguments || []
        next PAIRS.none?(c.name) if c.block.is_a?(Prism::BlockArgumentNode) && !c.block.expression.is_a?(Prism::SymbolNode)

        !%i[call yield === curry >> << parameters].include?(c.name) || c.receiver.nil? || (as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode))
      end && @nodes.grep(Prism::YieldNode).all? { |y| y.arguments&.arguments&.size == 1 && !y.arguments.arguments[0].is_a?(Prism::SplatNode) }
    end
  end

  # `k.to_proc` を読む形にすると、後の段がほかの Proc を読めなくなるファイルのための SendPass（harness/ast.rb の read_first）
  class SendStrictPass < SendPass
    private

    def strict? = true
  end

  # 文面にない名前の `Symbol#to_proc` を、送らずに対象外で止める SendPass（harness/ast.rb の read_ways の named）
  class NamedSendPass < SendPass
    private

    def no_symbol(*) = NO_SYMBOL
  end
end
