# frozen_string_literal: true

require_relative "source_rewrite_namespaces"
require_relative "source_rewrite_time"

module SourceRewrite
  # Time を継承したクラス、値として渡す Time、クラスのメソッドを足した `class Time`（docs/decisions/2026-12-25-time-classes.md）。
  #
  #   class Stamp < Time; end; [Time, Stamp].each { |k| p k.at(0).class }
  #
  # 代わりのクラス（harness/library_sources/time.rb）に `at`・`now` などを持たせ、`Time` をどこでもその名前にする。`Stamp.at(0)` も `k.at(0)` も
  # `super` も、ふつうのクラスと同じ形になるので、後の段が読む。TimePass と違い、クラスの値はいつも代わりのクラスで、名前を見せるところで直す。
  class TimeClassPass < TimePass
    include ShownNames

    SINGLETON = {
      at: "def self.at(*xs) = __sr_time_into(Time__sr.at_list(xs, :keep))",
      now: "def self.now = __sr_time_into(Time__sr.now(nil))",
      utc: "def self.utc(*xs) = __sr_time_into(Time__sr.utc(xs))",
      gm: "def self.gm(*xs) = __sr_time_into(Time__sr.utc(xs))",
      local: "def self.local(*xs) = __sr_time_into(Time__sr.local(xs))",
      mktime: "def self.mktime(*xs) = __sr_time_into(Time__sr.local(xs))",
      __sr_time_zoned_at: "def self.__sr_time_zoned_at(xs, z) = __sr_time_into(Time__sr.at_list(xs, Time__sr.offset(z)))",
      __sr_time_zoned_now: "def self.__sr_time_zoned_now(xs, z) = __sr_time_into(Time__sr.now(z.nil? ? nil : Time__sr.offset(z)))",
      __sr_time_zoned_new: "def self.__sr_time_zoned_new(xs, z) = __sr_time_into(xs.empty? ? Time__sr.now(z.nil? ? nil : Time__sr.offset(z)) : Time__sr.make(xs, z))"
    }.freeze
    # 時差を渡せるもの
    ZONED = { at: :__sr_time_zoned_at, now: :__sr_time_zoned_now, new: :__sr_time_zoned_new }.freeze
    # それぞれが使う、Time__sr の関数
    USES = { at: %i[at_list], now: %i[now], utc: %i[utc], gm: %i[utc], local: %i[local], mktime: %i[local],
             __sr_time_zoned_at: %i[at_list offset], __sr_time_zoned_now: %i[now offset], __sr_time_zoned_new: %i[now offset make] }.freeze
    # 中身は Time__sr_parts に入れて渡す。クラスが自分で定義する initialize は `__sr_time_init` にして、`at` などが呼ばないようにする
    BASE = "def initialize(*xs); xs.size == 1 && xs[0].is_a?(Time__sr_parts) ? __sr_time_set(xs[0]) : __sr_time_init(*xs); end; " \
           "def __sr_time_set(x); @s = x.s; @n = x.n; @r = x.r; @z = x.z; @f = x.f; @w = x.w; self; end; " \
           "def __sr_time_parts = Time__sr_parts.new(@s, @n, @r, @z, @f, @w); " \
           "def self.__sr_time_into(t) = new(t.__sr_time_parts)"
    # 中身の変数。クラスが自分の `@n` を持てるように、名前を変える
    IVARS = /(?<![@\w])@([snrzfw])\b/
    FIELD = '@__sr_\1'
    # 自分の initialize が super を呼ばなかった Time は、CRuby では使うところで TypeError になる
    BARE = "__sr_time_init(*xs); __sr_out_of_model(\"a Time whose initialize does not call super\") if @s.nil?; end"
    MAKE = "def __sr_time_init(*xs); __sr_time_set((xs.empty? ? Time__sr.now(nil) : Time__sr.make(xs, nil)).__sr_time_parts); end"
    NO_MAKE = "def __sr_time_init(*xs) = __sr_out_of_model(\"Time.new of a class that is not known from the source\")"
    PARTS = "class Time__sr_parts; def initialize(s, n, r, z, f, w); @s = s; @n = n; @r = r; @z = z; @f = f; @w = w; end; " \
            "def s = @s; def n = @n; def r = @r; def z = @z; def f = @f; def w = @w; end"
    LIBRARY_MAKERS = %i[strptime rfc2822 rfc822 httpdate zone_offset force_zone! make_time apply_offset].freeze
    # 名前と中身が食い違うのが見えるか、代わりのクラスの作りが見えるもの
    SEEN = /\b(?:singleton_class|singleton_methods|instance_method|allocate|const_get|class_eval|class_exec|initialize_copy|initialize_dup|initialize_clone|full_message|detailed_message|respond_to_missing\?|inherited|subclasses)(?!\w)/n

    private

    def plan
      return if !@src.match?(/\bTime\b/n) || @src.include?("Time__sr")

      @library = @nodes.select { |n| library?(n) }
      @times = @nodes.select { |n| time_constant?(n) }
      @classes = time_classes
      return unless needed?

      check_classes
      @helpers = []
      @singletons = []
      @zoned = []
      @local = !code.match?(/\bENV\b/n)
      @times.each { |n| @edits[n] = -> { NAME } }
      zoned_calls
      initializers
      singletons
      unknown_makers
      convert
      @library.each { |n| @edits[n] = -> { "nil" } }
      names
      prepend_definitions { definitions }
    end

    def time_constant?(n)
      return n.name == :Time && !@parent[n].is_a?(Prism::ConstantPathNode) if n.is_a?(Prism::ConstantReadNode)

      n.is_a?(Prism::ConstantPathNode) && n.slice.match?(/\A(?:Object)?::Time\z/)
    end

    # Time を継承したクラスの名前
    def time_classes
      out = []
      loop do
        more = @nodes.grep(Prism::ClassNode).select { |c| c.superclass && (@times.include?(c.superclass) || out.include?(c.superclass.slice.to_sym)) }.map { |c| c.constant_path.slice.delete_prefix("::").to_sym } - out
        return out if more.empty?

        out += more
      end
    end

    def needed? = @classes.any? || wanted?(@times) || reopened_above? || @times.any? { |n| n.is_a?(Prism::ConstantPathNode) || (header?(n) || !maker?(n) && !asked?(n)) }

    # Time の値にも届くメソッドを足す開き直し。Time のメソッドかどうかで分ける後の段が、代わりのクラスなら読める
    def reopened_above? = @times.any? && @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %w[Object Comparable Kernel].include?(n.constant_path.slice.delete_prefix("::")) }

    def check_classes
      raise GiveUp if library_changed?
      raise GiveUp if code.match?(SEEN) || code.scan(HIDDEN).any? { |w| !elsewhere?(w.to_sym) } || @classes.any? { |c| c.name.include?("::") }

      @nodes.each do |n|
        case n
        when Prism::DefNode
          raise GiveUp if %i[class freeze frozen? dup clone hash eql? instance_of? is_a? equal?].include?(n.name) && time_body?(enclosing(n, Prism::ClassNode, Prism::ModuleNode))
          raise GiveUp if n.receiver && n.name == :new && time_body?(enclosing(n, Prism::ClassNode, Prism::ModuleNode))
        when Prism::SuperNode, Prism::ForwardingSuperNode
          # `class Time` の中の super は、代わりのクラスでは Object まで行ってしまう
          raise GiveUp if (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)).is_a?(Prism::ClassNode) && @times.include?(c.constant_path)
        when Prism::ModuleNode
          # モジュールの initialize を Time のクラスに入れると、`at` などまで動かしてしまう
          raise GiveUp if n.constant_path.slice.match?(/\A(?:::)?Time\z/) || descendants(n).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize && enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(n) }
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode then raise GiveUp if n.name == :Time
        when Prism::ConstantPathNode then raise GiveUp if n.slice.match?(/\bTime\b/) && !time_constant?(n)
        when Prism::CallNode
          raise GiveUp if n.name == :require && !library?(n) && n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::StringNode) && %w[time date].include?(a.unescaped) }
        end
      end
    end

    # Time と関係のない名前か。to_time などは `require "time"` が足すもので、method_missing はほかのクラスにあればよい
    def elsewhere?(name)
      return @library.empty? if %i[to_date to_datetime to_time].include?(name)

      name == :method_missing && @nodes.grep(Prism::DefNode).none? { |d| d.name == name && ((c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)).nil? || time_body?(c) || c.constant_path.slice == "Object") }
    end

    def time_body?(c) = c.is_a?(Prism::ClassNode) && time_name?(c.constant_path)

    def time_name?(n) = @times.include?(n) || (n.is_a?(Prism::ConstantReadNode) && @classes.include?(n.name))

    # --- 時差を渡す呼び出し ---

    # `k.at(0, in: "UTC")` は、受け手が Time のクラスだと文面からわかるときだけ読む
    def zoned_calls
      @nodes.grep(Prism::CallNode).each do |c|
        next unless ZONED.key?(c.name)

        *as, last = c.arguments&.arguments.to_a
        next unless last.is_a?(Prism::KeywordHashNode)
        next if last.elements.none? { |e| e.is_a?(Prism::AssocSplatNode) || (e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "in") }
        raise GiveUp unless c.receiver && c.block.nil? && !c.safe_navigation? && as.none? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a) }
        raise GiveUp if c.name == :new && own_initialize.any? && time_receiver?(c) && !@times.include?(c.receiver)

        zone = zone_of(last)
        name = ZONED[c.name]
        @singletons << name
        list = as.any?(Prism::SplatNode) ? -> { splat_array_text(as) } : -> { "[#{as.map { |a| text(a) }.join(", ")}]" }
        if time_receiver?(c)
          @edits[c] = -> { "#{text(c.receiver)}.#{name}(#{list.call}, #{text(zone)})" }
        else
          @zoned |= [name]
          @edits[c] = -> { "Time__sr.zoned_#{name.to_s.delete_prefix("__sr_time_zoned_")}(#{text(c.receiver)}, #{list.call}, #{text(zone)})" }
        end
      end
    end

    def time_receiver?(c)
      r = c.receiver
      return time_name?(r) if r && !r.is_a?(Prism::SelfNode) && !(r.is_a?(Prism::CallNode) && r.name == :class && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode)))

      d = enclosing(c, Prism::DefNode)
      inside = r.is_a?(Prism::CallNode) ? !d.nil? && !singleton?(d) : !d.nil? && singleton?(d)
      inside && time_body?(enclosing(c, Prism::ClassNode, Prism::ModuleNode))
    end

    # `in:` をつけた `k.at(…)` の k が文面からわからないとき、動いたところで見る。Time のクラスでなければ対象外で止まる
    def zoned_helper(name)
      # 自分の initialize を持つクラスの `new` は、時差を自分で受け取る
      ks = name == :__sr_time_zoned_new && own_initialize.any? ? [NAME] : [NAME, *@classes]
      "def self.zoned_#{name.to_s.delete_prefix("__sr_time_zoned_")}(k, xs, z); #{ks.map { |k| "return #{k}.#{name}(xs, z) if #{k} == k" }.join("; ")}; #{PREFIX}out_of_model(\"a time zone for something that is not a Time class\"); end"
    end

    # Time にも、このファイルにもないクラスの関数の呼び出し（`Time.zone`）は、いつも NoMethodError になる
    def unknown_makers
      return if code.match?(/\b(?:extend|define_singleton_method|define_method|send|instance_eval|class_eval|attr_\w+|include|prepend)\b/n)

      # `require "time"`・"date" が足すもの
      raise GiveUp if !@library.empty? && @nodes.grep(Prism::CallNode).any? { |c| LIBRARY_MAKERS.include?(c.name) && c.receiver && time_name?(c.receiver) }

      own = @nodes.grep(Prism::DefNode).map(&:name) + @nodes.flat_map { |n| alias_names(n).first(1) }
      @nodes.grep(Prism::CallNode).each do |c|
        next unless c.receiver && time_name?(c.receiver) && !Time.respond_to?(c.name, true) && !own.include?(c.name) && !(PARSERS.key?(c.name) || c.name == :zone_offset)
        next if c.name.match?(/\A__sr_|\W\z(?<![?!])/) || c.safe_navigation?
        raise GiveUp unless c.block.nil? && c.arguments&.arguments.to_a.all? { |a| value?(a) }

        @unknown = true
        @edits[c] = -> { "Time__sr.unknown(\"undefined method '#{c.name}' for class #{text(c.receiver).sub(NAME, "Time")}\")" }
      end
    end

    def value?(a) = [Prism::StringNode, Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::LocalVariableReadNode].any? { a.is_a?(_1) }

    def singleton?(d) = !d.receiver.nil? || !enclosing(d, Prism::SingletonClassNode).nil?

    # --- initialize ---

    def own_initialize = @own_initialize ||= @nodes.grep(Prism::DefNode).select { |d| d.name == :initialize && time_body?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) }

    def initializers
      own_initialize.each do |d|
        ps = d.parameters
        raise GiveUp if ps && (ps.keywords.any? || ps.keyword_rest || ps.block) || @times.include?(enclosing(d, Prism::ClassNode).constant_path)
        raise GiveUp if descendants(d).any? { |n| n.is_a?(Prism::SuperNode) && (n.block || n.arguments&.arguments.to_a.any?(Prism::KeywordHashNode)) }

        @edits[d] = -> { @src.byteslice(d.location.start_offset, d.name_loc.start_offset - d.location.start_offset) + "__sr_time_init".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) }
      end
    end

    # `class Time` の中の `class << Time` と、`class << self` の中の `alias_method :old_at, :at`
    def singletons
      @nodes.grep(Prism::SingletonClassNode).each do |c|
        next unless time_body?(up = enclosing(c, Prism::ClassNode, Prism::ModuleNode))

        @edits[c.expression] = -> { "self" } if c.expression.slice.delete_prefix("::") == up.constant_path.slice.delete_prefix("::")
        (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).each do |n|
          new, old = alias_names(n)
          next unless SINGLETON.key?(old)
          # 同じクラスの前で定義し直していれば、その別名になる（後の段が読む）。ほかのクラスのものは、どれの別名になるかわからない
          before = @nodes.grep(Prism::DefNode).select { |d| d.name == old && d.location.start_offset < n.location.start_offset && time_body?(enclosing(d, Prism::ClassNode, Prism::ModuleNode)) && singleton?(d) }
          next if before.any? { |d| enclosing(d, Prism::ClassNode).equal?(up) }
          raise GiveUp if before.any?

          @singletons << old
          @edits[n] = -> { SINGLETON[old].sub(/\Adef self\.\w+/, "def #{new}") }
        end
      end
    end

    def alias_names(n)
      return [n.new_name, n.old_name].map { |x| x.is_a?(Prism::SymbolNode) ? x.unescaped.to_sym : nil } if n.is_a?(Prism::AliasMethodNode)
      return [] unless n.is_a?(Prism::CallNode) && n.name == :alias_method && n.receiver.nil? && n.arguments&.arguments&.size == 2

      n.arguments.arguments.map { |x| x.is_a?(Prism::SymbolNode) ? x.unescaped.to_sym : nil }
    end

    # --- 名前を見せるところ ---

    def class_value?(n) = @times.include?(n)

    def back = ".gsub(\"#{NAME}\", \"Time\")"

    # シンボルの :p があるだけなら、`p` は組み込みのもの
    def show_call(n, own)
      return super unless %i[p pp].include?(n.name) && n.receiver.nil?
      raise GiveUp if own_names.include?(n.name) || @nodes.any? { |a| alias_names(a).first == n.name } || code.match?(/\bdefine_method\b/n) && own.include?(n.name)

      show_p(n)
    end

    # 意味論の `Array#inspect` は、このファイルのクラスのオブジェクトが入っていると表示しない。配列と Hash は1つずつ文字列にする
    def shown_text(a, x)
      return super if plain?(a) || !deep?

      "Time__sr.text(#{x})#{back}"
    end

    def name_call(n, own)
      return super unless n.name == :inspect && n.receiver && !n.safe_navigation? && !constant?(n.receiver) && !n.receiver.is_a?(Prism::SelfNode) && deep?

      shown(n, -> { "Time__sr.text(#{text(n.receiver)})" })
    end

    def shown(n, body = nil)
      return super unless body.is_a?(Proc)

      @edits[n] = -> { "#{body.call}#{back}" }
    end

    # Array・Hash の inspect がふつうのものか
    def deep? = @deep.nil? ? @deep = code.match?(/\b(?:pp?|inspect)\b/n) && !code.match?(/(?:\bclass\s+(?:::)?|<\s*(?:::)?)(?:Array|Hash|Enumerable|Object|Kernel)\b/n) : @deep

    TEXT = "def self.text(x, d = 0); __sr_out_of_model(\"a deeply nested value as a String\") if d > 20; return \"[\" + x.map { |y| text(y, d + 1) }.join(\", \") + \"]\" if x.is_a?(Array); return x.inspect if !x.is_a?(Hash) || x.empty?; " \
           "\"{\" + x.map { |k, v| (k.is_a?(Symbol) ? {k => 0}.inspect.delete_prefix(\"{\").delete_suffix(\"0}\") : text(k, d + 1) + \" => \") + text(v, d + 1) }.join(\", \") + \"}\"; end"

    # クラスが入っているかもしれない値を文字列にするところ
    def hidden_names!
      @nodes.each do |n|
        next if @edits[n]

        if n.is_a?(Prism::CallNode) then hidden_name(n)
        elsif texted?(n) && !plain?(n) then shown_value_of(n)
        end
      end
    end

    NAMERS = %i[name to_s inspect].freeze

    def hidden_name(n)
      if %i[puts print write].include?(n.name) && n.receiver
        n.arguments&.arguments.to_a.each { |x| shown_value_of(x) unless @edits[x] || plain?(x) }
      end
      raise GiveUp if n.name == :printf || (%i[send __send__ public_send method public_method to_proc].include?(n.name) && descendants(n).any? { |x| x.is_a?(Prism::SymbolNode) && NAMERS.include?(x.unescaped.to_sym) })
      return named_each(n) if (b = n.block).is_a?(Prism::BlockArgumentNode) && b.expression.is_a?(Prism::SymbolNode) && NAMERS.include?(b.expression.unescaped.to_sym)

      named = NAMERS.include?(n.name) && n.receiver && !constant?(n.receiver) && !number?(n.receiver)
      named ||= n.receiver && n.name == :join && !plain?(n.receiver)
      named ||= n.name == :% && n.receiver && !n.receiver.is_a?(Prism::IntegerNode) || %i[format sprintf].include?(n.name)
      return shown_value_of(n) if named || texted?(n) && !plain?(n)

      raise GiveUp if %i[full_message to_sym].include?(n.name) && n.receiver && !plain?(n.receiver)
    end

    def number?(n) = n.is_a?(Prism::CallNode) && FIXED_NUMBERS.include?(n.name) && !own_names.include?(n.name)

    FIXED_NUMBERS = %i[to_i to_f size length count year month day hour min sec].freeze

    def own_names = @own_defs ||= @nodes.grep(Prism::DefNode).map(&:name)

    def shown_value_of(n)
      raise GiveUp if n.is_a?(Prism::SplatNode) || n.is_a?(Prism::KeywordHashNode) || (n.is_a?(Prism::CallNode) && (n.safe_navigation? || n.name.end_with?("=")))

      @shows = true
      @edits[n] = -> { "Time__sr.shown(#{inner(n)})" }
    end

    # `ks.map(&:name)` は `ks.map { |k| k.name }` として、1つずつ名前を戻す
    def named_each(n)
      raise GiveUp unless n.receiver && n.arguments.nil? && !n.safe_navigation?

      @shows = true
      v = temp
      @edits[n] = -> { "#{text(n.receiver)}.#{n.name} { |#{v}| Time__sr.shown(#{v}.#{n.block.expression.unescaped}) }" }
    end

    SHOW = "def self.shown(x); return x.gsub(\"#{NAME}\", \"Time\") if x.is_a?(String) && x.include?(\"#{NAME}\"); return \"Time\" if #{NAME} == x; " \
           "__sr_out_of_model(\"a class in an Array as a String\") if x.is_a?(Array) && x.any? { |y| #{NAME} == y || y.is_a?(Array) }; x; end"

    # --- 代わりのクラスの文面 ---

    def definitions
      lib = TimePass.library
      @singletons |= SINGLETON.keys & mentioned
      made = makes?
      # クラスが定義し直したメソッドを、代わりのクラスの中の呼び出しが使わないように、中で使う方は別の名前にする
      # （モジュールのメソッドは、Time のクラスに入れるかもしれない。シンボルは、attr_reader や alias の名前かもしれない）
      @own = @nodes.grep(Prism::DefNode).select { |d| (c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)).is_a?(Prism::ModuleNode) || time_body?(c) }.map(&:name)
      @own = (@own + @nodes.grep(Prism::SymbolNode).filter_map { |n| n.unescaped.to_sym if n.unescaped.valid_encoding? }) & lib[:Time__sr_v].keys & inside
      seen = needs(lib, made)
      own = seen[:Time__sr_v].reject { _1 == :initialize }.flat_map do |m|
        d = lib[:Time__sr_v][m]
        [adapted(d, m), (adapted(d, :"__sr_time_own_#{m}") if @own.include?(m))].compact
      end
      helpers = seen[:Time__sr].map { |m| m == :here && local? ? "def self.here = #{PREFIX}zone" : adapted(lib[:Time__sr][m], nil) }
      helpers << "def self.raw(s, n, r, z, f) = #{NAME}.new(Time__sr_parts.new(s, n, r, z, f, nil))"
      helpers << SHOW if @shows
      helpers << TEXT if deep?
      helpers << "def self.unknown(m) = raise(NoMethodError, m)" if @unknown
      helpers += @zoned.map { zoned_helper(_1) }
      stubs = (TimePass.missing & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"Time##{m}\")" }
      parsers = PARSERS.select { |m, _| @library.any? && mentioned.include?(m) }.map { |m, f| "def self.#{m}(x) = __sr_time_into(Time__sr.#{f}(x))" }
      "#{PARTS}; class #{NAME}; include Comparable; #{[(own_initialize.any? ? BASE.sub("__sr_time_init(*xs); end", BARE) : BASE).gsub(IVARS, FIELD), made ? MAKE : NO_MAKE, *SINGLETON.values_at(*@singletons), *parsers, *own, *stubs].join("; ")}; end; module Time__sr; #{helpers.join("; ")}; end;"
    end

    # `Time.new` を呼びうるか
    def makes?
      @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::CallNode) && n.name == :new && !(n.receiver.is_a?(Prism::ConstantReadNode) && !time_name?(n.receiver))) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "new") } || own_initialize.any?
    end

    # 使うメソッドと、そこから呼ぶメソッドの名前
    def needs(lib, made)
      queue = lib[:Time__sr_v].keys.select { |m| mentioned.include?(m) || ALWAYS.include?(m) || @own.include?(m) }.reject { MAIL.include?(_1) && @library.empty? }.map { [:Time__sr_v, _1] }
      queue += USES.values_at(*@singletons).flatten.uniq.map { [:Time__sr, _1] }
      queue += %i[now make].map { [:Time__sr, _1] } if made
      queue += PARSERS.select { |m, _| @library.any? && mentioned.include?(m) }.values.map { [:Time__sr, _1] }
      queue += @helpers.uniq.map { [:Time__sr, _1] }
      queue << [:Time__sr_v, :to_f] if @helpers.include?(:to_float)
      seen = {}
      while (k = queue.shift)
        next if seen[k]

        seen[k] = true
        descendants(lib[k[0]][k[1]]).grep(Prism::CallNode).each do |n|
          queue << [:Time__sr_v, n.name] if lib[:Time__sr_v].key?(n.name) && inner_call?(n)
          queue << [:Time__sr, n.name] if lib[:Time__sr].key?(n.name) && (n.receiver.nil? || n.receiver.slice == "Time__sr")
        end
      end
      lib.to_h { |c, defs| [c, defs.keys.select { |m| seen[[c, m]] }] }
    end

    # 定義 d を name という名前にし、新しい Time の作り方と、定義し直された名前の呼び出しを直した文面
    def adapted(d, name)
      return "def __sr_time_with(z) = self.class.__sr_time_into(Time__sr.raw(@s, @n, @r, z, @f))".gsub(IVARS, FIELD) if name == :__sr_time_with

      from = d.location.start_offset
      out = d.slice.b
      cuts = []
      cuts << [d.name_loc, name.to_s] if name && name != d.name
      descendants(d).grep(Prism::CallNode).each do |c|
        cuts << [Prism::Location.new(d.location.send(:source), c.location.start_offset, c.message_loc.end_offset - c.location.start_offset), "Time__sr.raw"] if c.name == :new && c.receiver&.slice == NAME
        cuts << [c.message_loc, "__sr_time_own_#{c.name}"] if @own.include?(c.name) && c.receiver.nil? && !name.nil?
      end
      cuts.sort_by { |l, _| -l.start_offset }.each { |l, t| out[l.start_offset - from, l.length] = t.b }
      LibraryPass.one_line(out.force_encoding("UTF-8")).gsub(IVARS, FIELD)
    end
  end
end
