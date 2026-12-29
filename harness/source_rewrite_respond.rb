# frozen_string_literal: true

require_relative "respond_names"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_missing"
require_relative "source_rewrite_reflection"
require_relative "source_rewrite_visibility"

module SourceRewrite
  # `respond_to?` を、クラスごとのメソッドの一覧で答える式に書き換える（docs/decisions/2026-12-24-respond-to.md）。
  #
  #   Foo.respond_to?(:new)       → true
  #   x.respond_to?(m, all)       → __sr_responds(x, m, all)
  #
  # 組み込みのクラスの値と、クラスそのものは、固定した CRuby から作った表（respond_names.rb）で答える。ふつうのクラスのオブジェクトは、
  # 意味論の `respond_to?` に聞く。自分で定義した `respond_to?` と `respond_to_missing?` は、別の名前にして直接呼ぶ。
  class RespondPass < VisibilityPass
    include Prelude
    include Answers

    ASK = "#{PREFIX}responds"
    OWN = "#{PREFIX}own_respond_to"
    MISSING = "#{PREFIX}own_respond_missing"
    # 足した関数と、表で答える式
    ADDED = /def #{ASK}\w*\(.*? end; |" [^"]*"\.include\?\(" \#\{/n
    # 意味論の `respond_to?` が表で答えるクラス
    NATIVE = %w[NilClass TrueClass FalseClass Integer Float String Symbol Array Hash Range].freeze
    # 意味論に `is_a?` のないクラス。`x.class` の名前で見分ける
    BY_NAME = { "Regexp" => %r{(?<![\w)\]])\s/|=~|%r|\bRegexp\b|\(/}n, "MatchData" => /match|=~|\$~|\b(?:MatchData|scan)\b/n, "Time" => /\bTime\b/n, "Random" => /\bRandom\b/n, "Thread" => /\bThread\b/n,
                "IO" => /\$std|\bSTD(?:IN|OUT|ERR)\b|\bIO\b|\$[<>]/n }.freeze
    # 値があるかを文面で見分けるクラス
    MADE = { "Rational" => /\dr\b|\bRational\b|\bto_r\b|rationalize/n, "Complex" => /\di\b|\bComplex\b|\bto_c\b/n, "Proc" => /->|\b(?:proc|lambda|Proc|to_proc|method)\b|&\w/n, "Set" => /\bSet\b|to_set/n,
             "Enumerator" => /\b(?:Enumerator|to_enum|enum_for|each\w*|map|select|chars|bytes|lines|times|upto|downto|step|with_index)\b/n }.freeze
    # MethodPass がまだ書き換えていない Method の値を見分ける名前（文面に Method と書くと、MethodPass が止まる）
    METHODS = /\bmethod\b/n
    # 意味論に `is_a?` のない例外クラス（子のないもの）
    UNREAD_ERRORS = %w[SystemExit SystemCallError SyntaxError LoadError SignalException Interrupt].freeze
    # 表がファイルの文面から決まらなくなるもの
    LATE = /\b(?:define_method|define_singleton_method|undef|undef_method|remove_method|class_eval|class_exec|module_eval|instance_eval|refine|using|method_added|singleton_method_added|const_missing|prepend|BasicObject|Forwardable|Delegator|SimpleDelegator|DelegateClass|eval|const_set|remove_const)(?!\w)/n
    # Ruby が値に暗黙に問い合わせる変換の名前。`respond_to?` を定義し直すと、変換するかどうかも変わる
    CONVERSIONS = MissingPass::CONVERSIONS
    MIXES = %i[include extend].freeze
    # 本体の文のうち、メソッドを増やさないか、read_body が読むもの
    BODY = (MARKS + CLASS_MARKS + ATTRS.keys + MIXES + %i[alias_method private_constant module_function freeze]).freeze

    # モジュールの中の例外クラスの例外が起きうる文面
    NESTED_ERRORS = /::[A-Z]\w*Error|Errno|encod|unicode_normalize|\b(?:Socket|File|Dir|IO|Math|sqrt|JSON)\b/n
    ADDING = /\brequire\b[ (]*["'](?!(?:set|stringio|strscan|ostruct|monitor|thread|fiber|rational|complex|enumerator)["'])/n
    # 本体の文でなければ、表に入らないもの
    ADDS = (MARKS + CLASS_MARKS + ATTRS.keys + %i[extend alias_method module_function]).freeze
    EVALS = %i[class_eval class_exec module_eval module_exec instance_eval eval define_singleton_method].freeze

    # public の範囲に書いても、Ruby が private にするメソッド
    HIDDEN = %w[initialize initialize_copy initialize_clone initialize_dup respond_to_missing?].freeze

    # public のメソッドと、そうでないメソッド
    Table = Struct.new(:open, :hidden)

    private

    def plan
      @asks = @nodes.grep(Prism::CallNode).select { |n| n.name == :respond_to? }
      return if @asks.empty? && @nodes.grep(Prism::DefNode).none? { own?(_1) }
      # 組み込みのクラスにメソッドを足すライブラリと、Enumerator::Lazy
      return if code.match?(ADDING) || code.match?(/\b(?:lazy|Lazy)\b/n) && code.match?(MADE["Enumerator"])
      return if helpers_redefined? || @nodes.any? { |n| space?(n) && CORE_NAMES.include?(n.name) && !(n.is_a?(Prism::ClassNode) && n.superclass) } || code.match?(/\bBasicObject\b/n)
      # トップレベルの public は、どのオブジェクトも答えるメソッドを作る
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :public && n.receiver.nil? && @parent[@parent[n]].is_a?(Prism::ProgramNode) }

      if @nodes.grep(Prism::DefNode).any? { |n| n.name == :method_missing }
        # `method_missing` のあるクラスの値の答えは、MissingPass が決める
        return if @nodes.grep(Prism::DefNode).any? { own?(_1) }

        @only_modules = true
      end
      return if (@nodes.grep(Prism::DefNode).none? { own?(_1) } && @asks.all? { plain?(_1) } && !code.match?(needed))

      raise GiveUp if code.match?(/\bpublic\b.*\b(?:initialize|respond_to_missing\?)/n)

      read_file
      owns
      @names = @asks.map { |n| names_of(arguments(n).first(1))&.first || passed_name(n) }
      @names = @names.include?(nil) ? nil : @names.grep(Symbol).map(&:to_s).uniq
      done = @asks.select { |n| ask(n) }
      raise GiveUp if (@owned.any? || @missing.any?) && done.size < @asks.size
      return if done.empty? && @owned.empty? && @missing.empty?

      prepend_definitions { definitions }
    rescue GiveUp
      @edits.clear
    end

    def own?(n) = n.is_a?(Prism::DefNode) && %i[respond_to? respond_to_missing?].include?(n.name)

    # 意味論がそのまま読む形か
    def plain?(n) = n.receiver && !n.receiver.is_a?(Prism::SelfNode) && !n.receiver.is_a?(Prism::ConstantReadNode) && arguments(n).size == 1

    # 意味論の `respond_to?` では答えられない値がありうるか
    def needed = @needed ||= Regexp.union(/\b(?:private|protected|module_function|private_class_method|Struct|Data|Comparable|Enumerable)\b|\.class\b|\bError\b|rescue/n, *BY_NAME.values, *MADE.values, METHODS)

    # --- このファイルのクラス ---

    def read_file
      @entries, @singles = Array.new(2) { Hash.new { |h, m| h[m] = [] } }
      @read = {}.compare_by_identity
      @marks = @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && (MARKS + CLASS_MARKS).include?(n.name) }
      spaces.each { |name, cs| cs.each { |c| read_body(name, c) } }
      raise GiveUp unless @marks.all? { @read[_1] }
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode).any? { stray?(_1) }
    end

    # メソッドを増やすもののうち、クラス・モジュールの本体（`class << self` の中も）の文でないもの。条件やメソッドの中にあって、いつ動くかが
    # 文面から決まらないものと、受け手のあるもの（`o.extend(M)`・`K.class_eval { … }` など）。表に入らないので、答えられない
    def stray?(n)
      case n
      when Prism::ClassNode, Prism::ModuleNode then !spaces[n.name]&.include?(n)
      when Prism::DefNode then !n.name.start_with?(PREFIX) && !(top?(n) ? n.receiver.nil? : in_body?(n) || in_record?(n))
      when Prism::AliasMethodNode then !in_body?(n) && !in_record?(n)
      when Prism::CallNode
        # 中身がこのファイルに見えるブロックの def は、上で見る。文字列は見えない
        return true if EVALS.include?(n.name) && !(n.name == :instance_eval && n.block.is_a?(Prism::BlockNode))
        return false unless ADDS.include?(n.name) || n.name == :include && !(n.receiver && arguments(n).none?(Prism::ConstantReadNode))

        !(n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) || !in_body?(n)
      end
    end

    # クラス・モジュールの本体に直接書いた文か、その文の `private def f` などの引数か
    def in_body?(n)
      s = n
      s = @parent[@parent[s]] while @parent[s].is_a?(Prism::ArgumentsNode) && @parent[@parent[s]].then { |c| c.is_a?(Prism::CallNode) && c.receiver.nil? && BODY.include?(c.name) }
      up = @parent[s].is_a?(Prism::StatementsNode) ? @parent[@parent[s]] : nil
      up = @parent[@parent[up]] if up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode) && @parent[up].is_a?(Prism::StatementsNode)
      up.respond_to?(:name) && (up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)) && !!spaces[up.name]&.include?(up)
    end

    def in_record?(d)
      b = @parent[@parent[d]]
      b.is_a?(Prism::BlockNode) && record?(@parent[b])
    end

    # クラス k の値が（single なら k 自身が）持つメソッドの表
    def table(k, single)
      (@tables ||= {})[[k, single]] ||= begin
        raise GiveUp if late? || @nodes.grep(Prism::CallNode).any? { |n| n.name == :extend && n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
        raise GiveUp if @nodes.of(Prism::DefNode, Prism::SingletonClassNode).any? { |n| n.is_a?(Prism::DefNode) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) || n.is_a?(Prism::SingletonClassNode) && !n.expression.is_a?(Prism::SelfNode) }

        t = layers(k, single).reverse.reduce(Table.new([], [])) do |a, (open, hidden, lost)|
          Table.new((a.open | open) - hidden - (lost || []), (a.hidden | hidden) - open - (lost || []))
        end
        with_top(t)
      end
    end

    # トップレベルの def は、すべてのオブジェクトの private のメソッドになる
    def with_top(t) = Table.new(t.open, t.hidden | (top_names - t.open))

    def top_names = @top_names ||= tops.grep(Prism::DefNode).select { _1.receiver.nil? }.map { _1.name.to_s }.uniq

    # まだ定義していないときに尋ねうるもの
    def late_names = @late_names ||= tops.select { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && asked_before?(d) }.map { _1.name.to_s } & (@names || top_names)

    # クラスの本体の途中で尋ねうる、後ろに書いた def・include などの名前。`class B; p new.respond_to?(:f); def f = 1; end`
    def late_members
      @late_members ||= spaces.values.flatten.flat_map do |c|
        body = body_of(c)
        first = body.index { |s| descendants(s).any? { |n| @asks.include?(n) && enclosing(n, Prism::DefNode).nil? } || !quiet?(s) && !body_word?(s) && @asks.any? { enclosing(_1, Prism::DefNode) } }
        first ? body.drop(first).select { |s| !s.is_a?(Prism::CallNode) || body_word?(s) }.flat_map { |s| added_names(s) } : []
      end.uniq & (@names || own_names)
    end

    # 本体の文 s が足すメソッドの名前
    def added_names(s)
      names = descendants(s).grep(Prism::DefNode).map { _1.name.to_s }
      descendants(s).each do |n|
        next names << (names_of([n.new_name]) || raise(GiveUp))[0].to_s if n.is_a?(Prism::AliasMethodNode)
        next unless n.is_a?(Prism::CallNode) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode))

        if MIXES.include?(n.name)
          arguments(n).each { |m| names.concat(m.is_a?(Prism::ConstantReadNode) ? layers(m.name, false).flat_map(&:first) : raise(GiveUp)) }
        elsif ATTRS.key?(n.name)
          names.concat((names_of(arguments(n)) || raise(GiveUp)).flat_map { |m| ATTRS[n.name].map { "#{m}#{_1}" } })
        elsif n.name == :alias_method
          names << (names_of(arguments(n).first(1)) || raise(GiveUp))[0].to_s
        end
      end
      names
    end

    # `attr_reader :x`・`private def f` など、定義のほかに何も動かさない文
    def body_word?(s) = s.is_a?(Prism::DefNode) || s.is_a?(Prism::CallNode) && s.receiver.nil? && BODY.include?(s.name)

    # 定義や値の並びを後から変えるものがあるか。`respond_to?` に尋ねる名前だけなら、変わらない
    def late?
      return @late unless @late.nil?

      # 名前で呼ぶ書き方がなければ、Symbol と文字列は尋ねる名前でしかない
      by_name = code.match?(/\b(?:send|__send__|public_send|method|public_method|instance_method|to_proc|inject|reduce)\b|&/n)
      @late = code.match?(LATE) && @nodes.any? do |n|
        next true if n.is_a?(Prism::UndefNode)

        name = case n
               when Prism::CallNode, Prism::DefNode, Prism::ConstantReadNode then n.name
               when Prism::SymbolNode, Prism::StringNode then n.unescaped if by_name && (@asks || []).none? { |a| arguments(a)[0].equal?(n) }
               end
        name && name.to_s.b.match?(/\A#{LATE}\z/n)
      end
    end

    # 近いほうから、足すメソッドの並び
    def layers(k, single)
      raise GiveUp if (@seen ||= []).include?(k)

      @seen.push(k)
      if (r = record_of(k)) then return record_layers(k, r, single) end
      return core_layers(k, single) unless spaces[k]
      raise GiveUp if spaces[k].size > 1 || CORE_NAMES.include?(k)

      c = spaces[k][0]
      raise GiveUp unless body_of(c).all? { |s| readable?(s) } && (c.body.nil? || c.body.is_a?(Prism::StatementsNode))

      own = (single ? @singles : @entries).filter_map { |m, es| (e = es.find { _1.owner == k }) && [m.to_s, e.vis == :public && (single || !HIDDEN.include?(m.to_s))] }
      near = [own.filter_map { |m, open| m if open }, own.filter_map { |m, open| m unless open } | (single ? [] : ["initialize"])]
      up = c.is_a?(Prism::ClassNode) ? c.superclass : nil
      above = if up then parent_layers(up, single)
              # `S = Struct.new(:a)` の後の `class S`
              elsif (r = written(k)) then record_layers(k, r, single)
              elsif single then [c.is_a?(Prism::ClassNode) ? RespondNames::CLASS : RespondNames::MODULE]
              elsif c.is_a?(Prism::ClassNode) then [RespondNames::OBJECT]
              else []
              end
      if (moved = module_functions(c)).any?
        near = single ? [near[0] | moved, near[1]] : [near[0] - moved, near[1] | moved]
      end
      [near, *mixed(c, single ? :extend : :include), *above]
    ensure
      @seen&.delete(k)
    end

    # `module_function` で、モジュールの関数になり、値からは見えなくなるメソッド
    def module_functions(c)
      on = false
      body_of(c).flat_map do |s|
        next (on && s.receiver.nil? ? [s.name.to_s] : []) if s.is_a?(Prism::DefNode)
        next [] unless s.is_a?(Prism::CallNode) && s.receiver.nil?
        next [on = false].reject(&:!) if MARKS.include?(s.name) && arguments(s).empty?
        raise GiveUp if on && ATTRS[s.name]
        next [] unless s.name == :module_function
        next [on = true].reject(&:itself) if arguments(s).empty?

        marked(s).map(&:to_s)
      end
    end

    def readable?(s)
      case s
      when Prism::DefNode, Prism::AliasMethodNode, Prism::ConstantWriteNode, Prism::SingletonClassNode, Prism::ClassNode, Prism::ModuleNode, Prism::InstanceVariableWriteNode, Prism::ClassVariableWriteNode, Prism::GlobalVariableWriteNode then true
      when Prism::CallNode then BODY.include?(s.name) || !s.receiver.nil? || %i[puts p print].include?(s.name) || s.name.start_with?(PREFIX)
      end
    end

    def parent_layers(up, single)
      return layers(up.name, single) if up.is_a?(Prism::ConstantReadNode)
      return record_layers(nil, up, single) if record?(up)

      raise GiveUp
    end

    # 上のクラスがもう入れているモジュールは、下のクラスで入れても何も起きない
    def mixed(c, verb)
      kept = mixed_above(c, verb)
      body_of(c).select { |s| s.is_a?(Prism::CallNode) && s.name == verb && (s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)) }.reverse.flat_map do |s|
        arguments(s).flat_map { |a| a.is_a?(Prism::ConstantReadNode) ? (kept.include?(a.name) ? [] : layers(a.name, false)) : raise(GiveUp) }
      end
    end

    def mixed_above(c, verb)
      names = []
      seen = [c]
      while c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode) && (c = spaces[c.superclass.name]&.first) && !seen.include?(c)
        seen << c
        names += body_of(c).select { |s| s.is_a?(Prism::CallNode) && s.name == verb && (s.receiver.nil? || s.receiver.is_a?(Prism::SelfNode)) }.flat_map { arguments(_1) }.grep(Prism::ConstantReadNode).map(&:name)
      end
      names.flat_map { |m| [m, *(ups(m) if spaces[m])] }.uniq
    end

    def core_layers(k, single)
      raise GiveUp unless CORE_NAMES.include?(k) || CORE_ERRORS.include?(k)
      return [RespondNames::OBJECT] if k == :Object && !single
      return single_core(k.to_s) if single
      return [RespondNames::MIXED[k.to_s]] if RespondNames::MIXED[k.to_s]

      [RespondNames::VALUES[k.to_s] || raise(GiveUp), RespondNames::OBJECT]
    end

    def single_core(k) = [RespondNames::SELVES[k] || raise(GiveUp), RespondNames::VALUES.key?(k) || %w[Object Class Module].include?(k) ? RespondNames::CLASS : RespondNames::MODULE]

    # `S = Struct.new(:a)`・`S = Data.define(:a)` の右辺
    def record_of(k)
      written(k) unless spaces[k]
    end

    # 定数 k に代入する、`Struct.new(:a)`・`Data.define(:a)`。代入しなければ nil
    def written(k)
      ws = @nodes.grep(Prism::ConstantWriteNode).select { |n| n.name == k }
      raise GiveUp if ws.size > 1 || ws.size == 1 && !(record?(ws[0].value) && top_write?(ws[0]))

      ws[0]&.value
    end

    def record_layers(_, call, single)
      core = call.receiver.name.to_s
      ms = names_of(arguments(call).reject { _1.is_a?(Prism::KeywordHashNode) }) || (arguments(call).empty? ? [] : raise(GiveUp))
      body = call.block ? (call.block.is_a?(Prism::BlockNode) && call.block.body.is_a?(Prism::StatementsNode) ? call.block.body.body : raise(GiveUp)) : []
      raise GiveUp unless body.all? { |s| s.is_a?(Prism::DefNode) }

      own = body.select { |d| d.receiver.nil? != single }.map { _1.name.to_s }
      own += single ? %w[[] members new] : ms.map(&:to_s) + (core == "Struct" ? ms.map { "#{_1}=" } : [])
      base = core_layers(core.to_sym, single)
      # `Struct.new` で作ったクラスは `Struct` にない名前を持ち、`Data.define` で作ったクラスは `define` を持たない
      own << "keyword_init?" if single && core == "Struct"
      [[own, single ? [] : ["initialize"], single && core == "Data" ? ["define"] : []], *base]
    end

    # --- 自分で定義した respond_to?・respond_to_missing? ---

    # 別の名前にする def。中身は、値を比べるだけのもの
    def owns
      @owned, @missing = {}, {}
      @nodes.grep(Prism::DefNode).select { own?(_1) }.each do |d|
        c = @parent[@parent[d]]
        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode) if @marks.any? { |m| m.equal?(enclosing(d, Prism::CallNode)) }
        raise GiveUp unless d.receiver.nil? && c && space?(c) && spaces[c.name]&.size == 1 && pure?(d)
        raise GiveUp if family(c.name).any? { |k| (@entries.select { |_, es| es.any? { _1.owner == k } }.keys & CONVERSIONS).any? }

        (d.name == :respond_to? ? @owned : @missing)[c.name] = d
        rename(d)
      end
      raise GiveUp if handed_equality?([*@owned.values, *@missing.values])

      # 名前で呼ぶと、変えた名前が見える
      raise GiveUp if (@owned.any? || @missing.any?) && @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::StringNode).any? { |n| n.is_a?(Prism::CallNode) && n.name == :respond_to_missing? || (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && %w[respond_to? respond_to_missing?].include?(n.unescaped) }
      raise GiveUp if @asks.any? { |n| n.is_a?(Prism::CallNode) && n.safe_navigation? } && @owned.any?
    end

    # k と、その子孫と、上にあるもの
    def family(k)
      spaces.each_key.select { |x| x == k || ups(x).include?(k) } | ups(k).select { spaces[_1] }
    end

    QUIET = %i[== != ! start_with? end_with? to_s to_sym include? match? && || nil? key? size respond_to?].freeze

    def pure?(d)
      ps = d.parameters
      return false if ps && (ps.block || ps.keywords.any? || ps.keyword_rest || ps.posts.any?)

      descendants(d.body || d).all? do |n|
        case n
        when Prism::CallNode then QUIET.include?(n.name) && n.block.nil?
        when Prism::LocalVariableWriteNode, Prism::YieldNode, Prism::DefNode then n.equal?(d)
        else !n.class.name.match?(/Write|Target|Rescue|Return|Block|Lambda/)
        end
      end
    end

    def rename(d)
      name = d.name == :respond_to? ? OWN : MISSING
      supers = descendants(d).select { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) }
      above = ups(enclosing(d, Prism::ClassNode, Prism::ModuleNode).name).any? { |k| @nodes.grep(Prism::DefNode).any? { |x| x.name == d.name && enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.name == k } }
      # 上のクラスの def に届く super は、名前を変えればそのまま届く
      supers.each { |s| @edits[s] = -> { super_text(s, d) } } unless above
      raise GiveUp if above && enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode)
      raise GiveUp if supers.any? { |s| s.is_a?(Prism::SuperNode) && (s.block || arguments(s).any? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) }) }

      @edits[d] = lambda do
        at = d.name_loc.end_offset
        "def #{name}".b + render(at, d.location.end_offset, [d.parameters, d.body].compact)
      end
    end

    def super_text(s, d)
      as = s.is_a?(Prism::SuperNode) ? arguments(s).map { text(_1) } : [*d.parameters&.requireds, *d.parameters&.optionals].map { _1.name.to_s }
      raise GiveUp if d.name == :respond_to_missing? && s.is_a?(Prism::SuperNode) && as.size != 2
      return "false" if d.name == :respond_to_missing?
      raise GiveUp if as.empty? || as.size > 2 || (s.is_a?(Prism::ForwardingSuperNode) && d.parameters&.rest)

      "#{ASK}_of_object(self, #{as[0]}, #{as[1] || "false"})"
    end

    # --- 呼び出し ---

    # `respond_to?` の定義し直しの中で、受け取った名前をそのまま渡すもの
    def passed_name(n)
      d = enclosing(n, Prism::DefNode)
      a = arguments(n)[0]
      d && own?(d) && a.is_a?(Prism::LocalVariableReadNode) && a.name == d.parameters&.requireds&.first&.then { _1.respond_to?(:name) ? _1.name : nil } ? :"" : nil
    end

    def ask(n)
      as = arguments(n)
      return false if n.block || n.safe_navigation? && !n.receiver || heredocs_in?(n) || ![1, 2].include?(as.size) || as.any? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) || _1.is_a?(Prism::ForwardingArgumentsNode) }
      return false if n.safe_navigation?

      r = n.receiver
      if (k = module_receiver(n))
        t = k == :none ? nil : self_table(k, n)
        return false if t.nil?

        @named = true unless names_of(as.first(1))
        @edits[n] = -> { answer_text(t, as) }
        return true
      end
      return false if @only_modules || r.nil? && enclosing(n, Prism::DefNode).nil? && enclosing(n, Prism::BlockNode).nil?

      all = as[1]
      @edits[n] = -> { "#{ASK}#{"_all" if all}(#{[r ? text(r) : "self", *as.map { text(_1) }].map { _1.b }.join(", ".b)})" }
      @used = true
    end

    # 受け手がクラス・モジュールそのものなら、その名前。決まらないものは :none
    def module_receiver(n)
      r = n.receiver
      return r.name if r.is_a?(Prism::ConstantReadNode) && (spaces[r.name] || CORE_NAMES.include?(r.name) && Object.const_defined?(r.name) && Object.const_get(r.name).is_a?(Module) || record_of(r.name))
      return nil unless r.nil? || r.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      return :none if d.is_a?(Prism::BlockNode) && enclosing(n, Prism::DefNode).nil?
      return nil if d.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?

      d = enclosing(n, Prism::DefNode)
      c = enclosing(d || n, Prism::ClassNode, Prism::ModuleNode)
      return nil if c.nil? || d && !singleton_def?(d) && !enclosing(d, Prism::SingletonClassNode)
      return :none if d.nil? && enclosing(n, Prism::SingletonClassNode) || spaces.each_key.any? { |x| x != c.name && ups(x).include?(c.name) } || !spaces[c.name]&.include?(c)
      # 本体の途中では、後ろに書いた def はまだない
      return :none if d.nil? && body_of(c).any? { |s| s.location.start_offset > n.location.start_offset && !(s.is_a?(Prism::DefNode) && s.receiver.nil?) && !(s.is_a?(Prism::CallNode) && !BODY.include?(s.name)) }

      c.name
    end

    # クラス k の本体の途中で動く呼び出しの後に、メソッドを足しうる文があるか。途中で尋ねると、まだないものがある
    def called_mid_body?(k)
      spaces[k].any? do |c|
        i = body_of(c).index { |s| !s.is_a?(Prism::DefNode) && [s, *descendants(s)].any? { |x| x.is_a?(Prism::CallNode) && !BODY.include?(x.name) } }
        i && body_of(c).drop(i + 1).any? { |s| !(s.is_a?(Prism::DefNode) && s.receiver.nil?) && !(s.is_a?(Prism::CallNode) && !BODY.include?(s.name)) }
      end
    end

    # クラス k 自身の表。k を後で開き直したり、k の値の前に尋ねたりするものは nil
    def self_table(k, n)
      # モジュールの定義し直しは、extend でクラス自身の答えになりうる
      return nil if (@owned.keys + @missing.keys).any? { |m| spaces[m][0].is_a?(Prism::ModuleNode) }
      # BEGIN は、書いた場所より前に動く
      return nil if enclosing(n, Prism::PreExecutionNode)

      later = late_names
      # その場で動く文より前に書いた def は、もうある
      later -= tops.select { |d| d.is_a?(Prism::DefNode) && d.location.end_offset <= n.location.start_offset }.map { _1.name.to_s } if enclosing(n, Prism::DefNode).nil?
      return nil if later.any? && (names_of(arguments(n).first(1))&.first&.to_s.then { _1.nil? || later.include?(_1) })
      return nil if spaces[k] && !enclosing(n, Prism::DefNode).nil? && called_mid_body?(k)
      return nil if spaces[k] && enclosing(n, Prism::DefNode).nil? && spaces[k][0].location.end_offset > n.location.start_offset && !enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.equal?(spaces[k][0])

      table(k, true)
    rescue GiveUp
      nil
    end

    # 表 t で答える式。引数の as[0] は名前
    def answer_text(t, as)
      m = names_of(as.first(1))&.first&.to_s
      all = as[1].nil? || as[1].is_a?(Prism::FalseNode) || as[1].is_a?(Prism::NilNode) ? false : as[1].is_a?(Prism::TrueNode) ? true : text(as[1])
      if m
        # 2つめの引数は、答えに関わらなくても求める
        first = "#{all}; " if all.is_a?(String) && !read_only?(as[1])
        return first ? "(#{first}true)" : "true" if t.open.include?(m)
        return first ? "(#{first}false)" : "false" unless t.hidden.include?(m)

        return all.is_a?(String) ? "(#{all} ? true : false)" : all.to_s
      end
      x, y = temp, temp
      "(#{x} = #{ASK}_name(#{text(as[0])}); #{"#{y} = (#{all}); " if all.is_a?(String)}#{within(t.open, x)}#{" || (#{all.is_a?(String) ? "#{y} && " : ""}#{within(t.hidden, x)})" if all}#{" ? true : false" if all.is_a?(String)})"
    end

    # x（文字列）が names にあるか。ファイルに尋ねる名前が全部書いてあれば、その名前だけを書く
    def within(names, x)
      names = names.map(&:to_s)
      names &= @names if @names
      within_names(names, x)
    end

    # 名前を逆さに書くのは、後の段が呼び出しの名前と取り違えないため（Listed と同じ）
    def within_names(names, x)
      return Listed.text(names, x) if names.size > 3
      return "false" if names.empty?

      names.map { "#{x}.reverse == #{_1.reverse.inspect}" }.join(" || ").then { names.size == 1 ? _1 : "(#{_1})" }
    end

    # --- 足す関数 ---

    def definitions
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| MARKS.include?(n.name) && n.receiver.nil? && top?(n) }

      return "" unless @used || @named || @owned.any?

      out = "def #{ASK}_name(m); return m.to_s if m.is_a?(Symbol) || m.is_a?(String); #{PREFIX}out_of_model(\"asking an object about a name that is not a Symbol or a String\"); end; "
      return out unless @used || @owned.any?

      own = derived_first(@owned.keys)
      missing = derived_first(@missing.keys)
      out << "def #{ASK}(o, m); #{own.map { |k| "return o.#{OWN}(m) if #{instance_test(k)}; " }.join}#{ASK}_of_object(o, m, false); end; "
      out << "def #{ASK}_all(o, m, all); #{own.map { |k| "return o.#{OWN}(m, all) if #{instance_test(k)}; " }.join}#{ASK}_of_object(o, m, all); end; "
      out << "def #{ASK}_of_object(o, m, all); return true if #{ASK}_by_table(o, #{ASK}_name(m), all); #{missing.map { |k| "return (o.#{MISSING}(m.to_sym#{", all" if @missing[k].parameters&.then { |ps| ps.requireds.size + ps.optionals.size + (ps.rest ? 2 : 0) } != 1}) ? true : false) if #{instance_test(k)}; " }.join}false; end; "
      hidden = RespondNames::OBJECT[1] | top_names
      out << "def #{ASK}_by_table(o, n, all); #{"#{PREFIX}out_of_model(\"asking an object about a name that this file defines later\") if #{within(late_names | late_members, "n")}; " if (late_names | late_members).any?}#{arms.join}#{answer("true", RespondNames::OBJECT[0])}#{answer("true", hidden, "all && ")}#{answer("false", hidden - own_names)}o.respond_to?(n); end; "
      out
    end

    # n が names にあれば value を返す文。尋ねる名前がどれも names になければ、何も書かない
    def answer(value, names, before = "")
      test = within(names, "n")
      test == "false" ? "" : "return #{value} if #{before}#{test}; "
    end

    # クラスやモジュールが自分で持つ名前。同じ名前の private のメソッドが Object にあっても、public のことがある
    def own_names = (@entries.keys + @singles.keys).map(&:to_s)

    # トップレベルの def の d より前に、尋ねうるか
    def asked_before?(d)
      return @asks.any? { _1.location.start_offset < d.location.start_offset } if @asks.none? { enclosing(_1, Prism::DefNode) }

      tops.any? { |s| s.location.start_offset < d.location.start_offset && !quiet?(s) && !space?(s) && !s.is_a?(Prism::DefNode) }
    end

    def derived_first(ks) = ks.sort_by { |k| -ups(k).size }

    # 意味論の `respond_to?` に聞けない値のクラスごとの答え
    def arms
      out = []
      files = derived_first(spaces.keys.select { spaces[_1][0].is_a?(Prism::ClassNode) })
      files.each do |k|
        if (t = known_table(k, special?(k)))
          out << arm(instance_test(k), t)
        elsif hidden_in_line?(k)
          hidden = hidden_names(k)
          test = within(hidden, "n")
          out << (test == "false" ? "" : "return all ? true : false if #{instance_test(k)} && #{test}; ")
          # 上のクラスで隠したものを、下のクラスが public にしている
          raise GiveUp if ups(k).any? { |u| spaces[u] && (hidden_names(u) - hidden).any? { |m| @names.nil? || @names.include?(m) } }
        end
        # 表のないクラスの値を、この後に並ぶ上のクラスの表で答えてしまう
        raise GiveUp if t.nil? && ups(k).any? { |u| files.include?(u) && known_table(u, special?(u)) }
      end
      records = @nodes.grep(Prism::ConstantWriteNode).select { |n| record?(n.value) && top_write?(n) }.map(&:name).uniq
      records.each { |k| out << arm(instance_test(k), table(k, false)) }
      out.concat(class_arms(files + records))
      # 下のクラス（Enumerator::Chain など）には `next` のないものがあるので、意味論が値を見て答える
      out << "return all ? #{PREFIX}out_of_model(\"asking an Enumerator with true\") : o.respond_to?(n) if o.is_a?(Enumerator); " if code.match?(MADE["Enumerator"])
      MADE.except("Enumerator").each { |k, made| out << arm("o.is_a?(#{k})", core_table(k)) if code.match?(made) }
      out << arm(within_names(["Method"], "o.class.to_s"), core_table("Method")) if code.match?(METHODS)
      BY_NAME.each { |k, made| out << arm("o.class.to_s == \"#{k}\"", core_table(k)) if code.match?(made) }
      errors = CORE_ERRORS.map(&:to_s).select { |k| RespondNames::VALUES[k]&.any?(&:any?) && k != "Exception" && !UNREAD_ERRORS.include?(k) }
      if code.match?(/rescue|Error\b|Exception\b|\$!|StopIteration/n)
        same = errors.group_by { |k| core_table(k).then { |t| [within(t.open, "n"), within(t.hidden, "n")] } }
        base = core_table("StandardError").then { |t| [within(t.open, "n"), within(t.hidden, "n")] }
        # 下のクラスから順に調べる。モジュールの中の例外クラス（`Encoding::…`・`Errno::…`）の表は持たない
        same.except(base).values.flatten.sort_by { |k| -Object.const_get(k).ancestors.size }.each { |k| out << arm("o.is_a?(#{k})", core_table(k)) }
        out << "#{PREFIX}out_of_model(\"asking an exception of a class inside a module\") if o.is_a?(Exception) && o.class.to_s.include?(\"::\"); " if code.match?(NESTED_ERRORS)
        UNREAD_ERRORS.each { |k| out << arm("o.class.to_s == \"#{k}\"", core_table(k)) if code.include?(k) }
        out << arm("o.is_a?(Exception)", core_table("Exception"))
      end
      out.concat(native_arms)
      out
    end

    # 数や文字列などの値。尋ねる名前が全部わかれば表で答え、わからなければ、見えない名前だけを除いて意味論に尋ねる
    def native_arms
      return NATIVE.group_by { |k| core_table(k).then { |t| [(t.open & @names).sort, (t.hidden & @names).sort] } }.values.map { |ks| arm(ks.map { "o.is_a?(#{_1})" }.join(" || "), core_table(ks[0])) } if @names

      NATIVE.map do |k|
        t = core_table(k)
        # トップレベルに同じ名前の def があっても、値のクラスが public で持つ名前
        answer("true", t.open & top_names, "o.is_a?(#{k}) && ") + answer("all ? true : false", t.hidden - RespondNames::OBJECT[1] - top_names, "o.is_a?(#{k}) && ")
      end
    end

    # o が、ファイルのクラス k の値か。k を定義する前に尋ねうるなら、定数を読まずにクラスの名前で見る
    def instance_test(k)
      at = spaces[k]&.first || @nodes.grep(Prism::ConstantWriteNode).find { |n| n.name == k }
      return "o.is_a?(#{k})" unless asked_before?(at)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| %i[class to_s name inspect].include?(n.name) && (n.name == :class || singleton_def?(n)) } || at.is_a?(Prism::ConstantWriteNode)

      within_names([k, *spaces.each_key.select { |x| ups(x).include?(k) }].map(&:to_s), "o.class.to_s")
    end

    # must でなければ、決まらないときは nil（意味論の `respond_to?` に聞く）
    def known_table(k, must)
      table(k, false)
    rescue GiveUp
      raise if must
    end

    def arm(test, t)
      seen, more = within(t.open, "n"), within(t.hidden, "n")
      parts = [*(seen unless seen == "false"), *("(all && #{more} ? true : false)" unless more == "false")]
      "return #{parts.empty? ? "false" : parts.join(" || ")} if #{test}; "
    end

    def core_table(k)
      own, base = RespondNames::VALUES.fetch(k), RespondNames::OBJECT
      with_top(Table.new((base[0] | own[0]) - own[1] - own[2], (base[1] | own[1]) - own[0] - own[2]))
    end

    # 組み込みのクラスやモジュールから、メソッドを受け継ぐか
    def special?(k)
      c = spaces[k][0]
      up = c.superclass
      return true if up && (!up.is_a?(Prism::ConstantReadNode) || record_of(up.name) || CORE_NAMES.include?(up.name) && up.name != :Object)

      ups(k).any? { |u| %i[Comparable Enumerable].include?(u) || spaces[u] && spaces[u].any? { |x| x.is_a?(Prism::ClassNode) && x.superclass } && special?(u) }
    end

    def hidden_in_line?(k) = [k, *ups(k)].any? { |u| @entries.any? { |_, es| es.any? { |e| e.owner == u && e.vis != :public } } }

    def hidden_names(k)
      @entries.filter_map do |m, es|
        e = [k, *ups(k)].lazy.filter_map { |u| es.find { _1.owner == u } }.first
        m.to_s if e && e.vis != :public
      end
    end

    # クラスやモジュールを値にしているなら、クラスそのものの表。決まらないものは、意味論の対象外で止める
    def class_arms(ks)
      used = @nodes.grep(Prism::ConstantReadNode).select { |n| value_use?(n) }.map(&:name).uniq
      used |= ks if code.match?(/\.class\b(?!\.)/n)
      ks |= used.select { |k| spaces[k] || CORE_NAMES.include?(k) && Object.const_defined?(k) && Object.const_get(k).is_a?(Module) }
      (used & ks).map do |k|
        next "#{PREFIX}out_of_model(\"asking a class that this file defines later\") if #{within_names([k.to_s], "o.to_s")}; " if spaces[k] && asked_before?(spaces[k][0])

        arm(same_class("o", k), table(k, true))
      rescue GiveUp
        "#{PREFIX}out_of_model(\"asking a class whose methods are not known\") if #{same_class("o", k)}; "
      end
    end

    def value_use?(n)
      up = @parent[n]
      case up
      when Prism::CallNode then !up.receiver.equal?(n)
      when Prism::ArgumentsNode then !%i[include extend is_a? kind_of? instance_of? raise].include?(@parent[up].respond_to?(:name) ? @parent[up].name : nil)
      when Prism::ClassNode, Prism::ModuleNode, Prism::RescueNode, Prism::WhenNode, Prism::ConstantPathNode then false
      else true
      end
    end
  end
end
