# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_hidden_class"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # 組み込みの Time（docs/decisions/2026-12-16-time-utc.md）では読めない使い方をするファイルで、Time を spinelean の Ruby で書いた
  # 代わりのクラスにする（docs/decisions/2026-12-25-time-values.md）。
  #
  #   Time.at(0).utc.strftime("%Y")              Time__sr.at(0, :keep).utc.strftime("%Y")
  #   Time.new(2000, 1, 2, 3, 4, 5, "+09:00")    Time__sr.make([2000, 1, 2, 3, 4, 5, "+09:00"], nil)
  #
  # 代わりのクラスは harness/library_sources/time.rb。使うメソッドだけを入れる。ローカル時間の Time を作りうるファイルでは、環境の時差を
  # 外の入力 `__sr_zone`（harness/ast.rb が定数 `$%zone` に読む。docs/decisions/2026-12-25-time-zone-input.md）から読む。いまの時刻（`Time.now`・引数のない `Time.new`）は、
  # 外の入力 `__sr_clock`（定数 `$%clock`。docs/decisions/2026-12-25-current-time-input.md）から読む
  class TimePass < Pass
    include Prelude
    include HiddenClass

    NAME = "Time__sr_v"
    SOURCE = File.join(__dir__, "library_sources", "time.rb")
    MAKERS = { at: :at, utc: :utc, gm: :utc, local: :local, mktime: :local, new: :make, now: :now }.freeze
    # 環境の時差によらずに Time の中身を読むか、UTC にする呼び出し
    FIXED = %i[utc gmtime getutc getgm to_i tv_sec to_f to_r usec tv_usec nsec tv_nsec subsec].freeze
    # 環境の時差で答えが変わるメソッド
    LOCAL = %i[year month mon day mday hour min sec wday yday sunday? monday? tuesday? wednesday? thursday? friday? saturday? utc_offset gmt_offset gmtoff
               to_s inspect ctime asctime to_a xmlschema iso8601].freeze
    SHOWS = %i[p puts print].freeze
    # 組み込みの Time を受け取る変換。代わりのクラスは to_f などを持っていても、数としては受け取られない
    CONVERSIONS = { Float: :to_float, Array: :number, Integer: :number, Rational: :number, Complex: :number }.freeze
    FORMATS = %i[format sprintf printf].freeze
    # `require "time"` が足すクラスメソッドと、インスタンスのメソッド
    PARSERS = { iso8601: :schema, xmlschema: :schema, parse: :find }.freeze
    MAIL = %i[httpdate rfc2822 rfc822].freeze
    # 組み込みの Time が持たないメソッド
    NEW = (%i[strftime localtime getlocal deconstruct_keys respond_to?] + MAIL).freeze
    ASKS = %i[is_a? kind_of? instance_of? == !=].freeze
    # Time を返さないとわかる名前
    FIXED_VALUES = %i[to_i to_f to_r to_s to_a size length count usec nsec subsec abs].freeze
    LOCAL_VALUES = %i[year month mon day mday hour min sec wday yday utc_offset gmt_offset strftime inspect].freeze
    HIDDEN = /\b(?:Marshal|_dump|_load|ObjectSpace|Ractor|instance_variables|instance_variable_get|instance_variable_set|instance_eval|instance_exec|method_defined\?|instance_methods?|methods|method_missing|ancestors|refine|to_date|to_datetime|to_time)\b/n
    # 本物のファイルの時刻。FilePass が代わりのファイルにしたプログラムでは、時計と同じ列から作った Time になる
    FILE_TIMES = /\b(?:mtime|atime|birthtime|utime|lutime|newer\?|older\?)\b/n
    # 中身を見られうるので、いつも入れるメソッド
    ALWAYS = %i[initialize inspect to_s <=> hash eql?].freeze

    # 代わりのクラスの中の計算が使う値のクラスと、その上にあるもの
    INSIDE = %w[Integer Float Rational Numeric String Array Symbol NilClass Comparable Enumerable Object Kernel].freeze

    # 定義の本体: { Time__sr_v: { 名前 => def のノード }, Time__sr: … }
    def self.library
      @library ||= Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body.to_h do |n|
        [n.constant_path.slice.to_sym, n.body.body.grep(Prism::DefNode).to_h { |d| [d.name, d] }]
      end
    end

    # 代わりのクラスの中で呼ぶメソッドの名前
    def self.library_calls
      @library_calls ||= library.each_value.flat_map(&:values).flat_map do |d|
        out = []
        stack = [d]
        while (n = stack.pop)
          out << n.name if n.is_a?(Prism::CallNode)
          stack.concat(n.compact_child_nodes)
        end
        out
      end.uniq
    end

    # 代わりのクラスにない、Time のメソッド
    def self.missing = @missing ||= Time.instance_methods(false) - library[NAME.to_sym].keys

    # そのまま読めても、組み込みの Time では動いたら対象外で止まるとわかるファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/\bTime\b/n) && new(source, Prism.parse(source).value, nil).stops?

    def stops?
      times = time_reads
      times.any? { |n| maker?(n) } && wanted?(times)
    rescue GiveUp
      false
    end

    private

    def time_reads = @nodes.grep(Prism::ConstantReadNode).select { |n| n.name == :Time && !header?(n) }

    # `require "time"`（文として書いたもの）
    def library?(n)
      n.is_a?(Prism::CallNode) && n.name == :require && n.receiver.nil? && unused?(n) &&
        (as = n.arguments&.arguments.to_a).size == 1 && as[0].is_a?(Prism::StringNode) && as[0].unescaped == "time"
    end

    # 文として書いて、値を使わないか。最後の文の値は、トップレベルのほかでは使うかもしれない
    def unused?(n) = (up = @parent[n]).is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || !up.body.last.equal?(n))

    def plan
      return unless @src.match?(/\bTime\b/n)

      @library = @nodes.grep(Prism::CallNode).select { |n| library?(n) }
      times = time_reads
      @reopened = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.slice == "Time" }
      return unless wanted?(times)

      @helpers = []
      check(times)
      times.each { |n| maker?(n) ? maker(@parent[n]) : class_test(n) }
      convert
      @reopened.each { |c| @edits[c.constant_path] = -> { NAME } }
      @library.each { |n| @edits[n] = -> { "nil" } }
      hide_name
      prepend_definitions { definitions }
    end

    # `class Time` の Time か
    def header?(n) = @parent[n].is_a?(Prism::ClassNode) && @parent[n].constant_path.equal?(n)

    def maker?(n)
      c = @parent[n]
      c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && (MAKERS.key?(c.name) || PARSERS.key?(c.name))
    end

    # 組み込みの Time では読めない使い方があるか
    def wanted?(times)
      return true if times.any? { |n| maker?(n) ? !core?(@parent[n]) : asked?(n) } || @library&.any?

      times.any? { |n| maker?(n) } && @nodes.any? { |n| new_use?(n) || (local? && shows_local?(n)) }
    end

    # ローカル時間の Time を作りうるファイルか。`ENV["TZ"]` を書き換えると時差が途中で変わりうるので、ENV を使うファイルでは環境の時差を読まない
    def local?
      return @local unless @local.nil?

      return @local = false if @nodes.any? { |n| n.class.name.match?(/\APrism::Constant/) && n.respond_to?(:name) && %i[ENV ENV__sr].include?(n.name) }

      @local = time_reads.any? { |n| maker?(n) && makes_local?(@parent[n]) } ||
               @nodes.grep(Prism::CallNode).any? { |n| n.receiver && %i[getlocal localtime].include?(n.name) && !fixed_offset?(n.arguments&.arguments&.first) }
    end

    def makes_local?(c)
      up = @parent[c]
      return false if up.is_a?(Prism::CallNode) && up.receiver.equal?(c) && FIXED.include?(up.name) && MAKERS[c.name] == :at

      as = c.arguments&.arguments.to_a
      zone = as.last.elements.first.then { |a| a.is_a?(Prism::AssocNode) ? a.value : nil } if as.last.is_a?(Prism::KeywordHashNode)
      case MAKERS[c.name]
      when :local then true
      when :at then zone.nil?
      when :make
        return !as[0].unescaped.match?(/(?:UTC|Z|[-+]\d\d:?\d\d)\z/n) if zone.nil? && as.size == 1 && as[0].is_a?(Prism::StringNode)

        !fixed_offset?(zone || as[6]) || as.any?(Prism::SplatNode)
      when :now then !fixed_offset?(zone)
      else false
      end
    end

    # 時差を書いた引数か（nil になりうるものは、ローカル時間にするかもしれない）
    def fixed_offset?(a) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode].any? { a.is_a?(_1) } || (a.is_a?(Prism::CallNode) && a.name == :-@ && a.receiver.is_a?(Prism::IntegerNode))

    # 組み込みの Time だと、ローカル時間の Time で対象外になりうる使い方か
    def shows_local?(n)
      return n.receiver ? LOCAL.include?(n.name) : SHOWS.include?(n.name) && n.arguments&.arguments.to_a.any? { |a| time_value?(a) } if n.is_a?(Prism::CallNode)

      n.is_a?(Prism::EmbeddedStatementsNode) && n.statements&.body.to_a.any? { |a| time_value?(a) }
    end

    def time_value?(a) = a.is_a?(Prism::LocalVariableReadNode) || a.is_a?(Prism::InstanceVariableReadNode) || (a.is_a?(Prism::CallNode) && a.receiver.is_a?(Prism::ConstantReadNode) && a.receiver.name == :Time)

    def new_use?(n)
      case n
      when Prism::CallNode
        n.receiver && (NEW.include?(n.name) || (%i[+ -].include?(n.name) && n.arguments&.arguments&.first.then { |a| fraction?(a) }) || changes_zone?(n))
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode then %i[+ -].include?(n.binary_operator) && fraction?(n.value)
      when Prism::SymbolNode then NEW.include?(n.unescaped.to_sym)
      when Prism::HashPatternNode then true
      end
    end

    # 変数などの Time を UTC にする呼び出しか（組み込みの Time は書き換えられない）
    def changes_zone?(n) = %i[utc gmtime].include?(n.name) && n.arguments.nil? && !(n.receiver.is_a?(Prism::CallNode) && n.receiver.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.receiver.name == :Time)

    def fraction?(a) = a.is_a?(Prism::RationalNode) || (a.is_a?(Prism::CallNode) && a.receiver.nil? && a.name == :Rational)

    # 組み込みの Time が読む形か
    def core?(c)
      as = c.arguments&.arguments.to_a
      %i[at utc gm].include?(c.name) && as.any? && (c.name == :at || as.size <= 6) && as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::StringNode, Prism::NilNode].any? { a.is_a?(_1) } || literal_fraction?(a) }
    end

    def literal_fraction?(a) = a.is_a?(Prism::FloatNode) || a.is_a?(Prism::RationalNode) || (a.is_a?(Prism::CallNode) && a.receiver.nil? && a.name == :Rational)

    # Time を、クラスを調べる相手として書いているか
    def asked?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode) || up.is_a?(Prism::InNode)
      return %i[=== ==].include?(up.name) if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && ASKS.include?(c.name)
    end

    # 代わりのクラスの中の計算が使うメソッドを、ファイルが組み込みのクラスで定義し直しているか（`class Integer; def +(o) = …`）
    def library_changed?
      cores = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && INSIDE.include?(n.constant_path.slice.delete_prefix("::")) }
      names = cores.flat_map { |c| descendants(c) }.filter_map { |n| n.is_a?(Prism::DefNode) ? n.name : (n.unescaped.to_sym if n.is_a?(Prism::SymbolNode) && n.unescaped.valid_encoding? && !old_name?(n)) }
      names.intersect?(TimePass.library_calls)
    end

    # 定義する名前ではない Symbol。`alias_method :f, :empty?`・`alias f empty?` の写す元と、`respond_to?(:empty?)`
    def old_name?(n)
      up = @parent[n]
      return up.old_name.equal?(n) if up.is_a?(Prism::AliasMethodNode)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && (c.name == :respond_to? || c.name == :alias_method && up.arguments.size == 2 && up.arguments[1].equal?(n))
    end

    def check(times)
      raise GiveUp if library_changed?
      raise GiveUp if code.match?(HIDDEN) || (code.match?(FILE_TIMES) && !code.include?("class FileData__sr")) || times.any? { |n| !maker?(n) && !asked?(n) }
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ConstantPathNode, Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode, Prism::CallNode).any? do |n|
        case n
        when Prism::ClassNode then n.superclass&.slice&.match?(/\A(?:::)?Time\z/)
        when Prism::ConstantPathNode then n.slice.match?(/\A(?:(?:Object)?::)?Time\b/)
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode then n.name == :Time
        when Prism::CallNode then n.name == :require && !library?(n) && n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::StringNode) && %w[time date].include?(a.unescaped) }
        end
      end
      @reopened.each { |c| check_reopened(c) }
    end

    # 開き直した `class Time` が、代わりのクラスの中で呼ぶメソッドを定義し直したり、中で新しい Time を作ったりしないか
    def check_reopened(c)
      raise GiveUp unless c.is_a?(Prism::ClassNode)
      raise GiveUp if descendants(c).any? { |n| n.is_a?(Prism::DefNode) && n.receiver && (MAKERS.key?(n.name) || PARSERS.key?(n.name)) }

      descendants(c).each do |n|
        case n
        when Prism::DefNode then raise GiveUp if inside.include?(n.name) || MAKERS.key?(n.name) || PARSERS.key?(n.name) || n.name.start_with?(PREFIX)
        when Prism::CallNode then raise GiveUp if (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && (MAKERS.key?(n.name) || %i[alias_method define_method include prepend extend undef_method remove_method].include?(n.name))
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::AliasMethodNode, Prism::SuperNode, Prism::ForwardingSuperNode then raise GiveUp
        end
      end
    end

    # 代わりのクラスのメソッドが、自分に呼ぶメソッド
    def inside
      @inside ||= TimePass.library[NAME.to_sym].values.flat_map { |d| descendants(d).select { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? }.map(&:name) }.uniq & TimePass.library[NAME.to_sym].keys
    end

    # --- 書き換え ---

    # `Float(t)` は組み込みの Time と同じ値にし、`Integer(t)`・`Array(t)`・`"%d" % t`（CRuby と Spinel で違う）は対象外で止める。
    # `Rational(t)` は FillPass の関数が止める
    def convert
      @nodes.grep(Prism::CallNode).each do |c|
        as = c.arguments&.arguments.to_a
        if c.receiver.nil? && CONVERSIONS.key?(c.name) && as.any? && !plain?(as[0])
          raise GiveUp if as[0].is_a?(Prism::SplatNode)

          f = CONVERSIONS[c.name]
          @helpers << f
          @edits[c] = f == :number || as.size > 1 ? guarded(c) : -> { "Time__sr.#{f}(#{text(as[0])})" }
        elsif c.receiver.nil? ? FORMATS.include?(c.name) : c.name == :% && !names_only?(c.receiver)
          as = as[0].elements if c.name == :% && as[0].is_a?(Prism::ArrayNode)
          as.reject { |a| plain?(a) }.each { |a| guard(a) }
        end
      end
    end

    # 引数がどれも、Time なら対象外で止まる呼び出し
    def guarded(c)
      c.arguments.arguments.reject { |a| plain?(a) || a.is_a?(Prism::KeywordHashNode) }.each { |a| guard(a) }
      -> { inner(c) }
    end

    def guard(a)
      raise GiveUp if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a)
      return if a.is_a?(Prism::KeywordHashNode)

      @helpers << :number
      before = @edits[a]
      @edits[a] = -> { "Time__sr.number(".b + (before ? instance_exec(&before) : inner(a)).b + ")".b }
    end

    # Time にならないことが文面からわかる式か
    def plain?(a)
      case a
      when Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then true
      when Prism::CallNode then a.receiver && (FIXED_VALUES.include?(a.name) || LOCAL_VALUES.include?(a.name))
      else false
      end
    end

    # 数を受け取る指定のない書式か（`"%s"` と `"%p"` だけなら、Time を渡せる）
    def names_only?(r) = r.is_a?(Prism::StringNode) && r.unescaped.b.gsub("%%", "").scan(/%[-+ 0#\d.*]*(?:<\w+>|\{\w+\})?[-+ 0#\d.*]*(.)/n).all? { |(x)| "sp".include?(x) }

    # `is_a?(Time)`・`when Time` は代わりのクラスに聞く。`x.class == Time` は、x.class が Time を返すようにする
    def class_test(n)
      up = @parent[n]
      call = up.is_a?(Prism::CallNode) ? up : @parent[up]
      @edits[n] = -> { NAME } unless call.is_a?(Prism::CallNode) && %i[== !=].include?(call.name)
    end

    # 代わりのクラスの名前が、`x.class` と例外のメッセージに出ないようにする
    def hide_name
      caught = @nodes.grep(Prism::RescueNode).filter_map(&:reference)
      raise GiveUp unless caught.all?(Prism::LocalVariableTargetNode)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| %i[inspect message class].include?(n.name) && !added?(n) && !file_class?(n) && !(n.name != :class && plain_class?(n)) }

      caught = caught.map(&:name).uniq
      @nodes.each do |n|
        if exception?(n, caught)
          up = @parent[n]
          raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && CAUGHT.include?(up.name)
        elsif n.is_a?(Prism::CallNode) && n.name == :class && n.receiver && !class_name?(n.receiver) && !constant_value?(n.receiver)
          asked_class(n, { NAME => "Time" })
        elsif n.is_a?(Prism::CallNode) && %i[message inspect].include?(n.name) && exception?(n.receiver, caught)
          @edits[n] = -> { "#{inner(n)}.gsub(\"#{NAME}\", \"Time\")" }
        end
      end
    end

    # 例外のクラスではないと文面からわかるクラスの中の def か
    def plain_class?(d) = (c = @parent[@parent[d]]).is_a?(Prism::ClassNode) && c.superclass.nil? && !CORE_NAMES.include?(c.name)

    # FilePass が置いた、代わりの IO・File・Dir の中の def か
    def file_class?(d) = code.include?("class FileData__sr") && (c = enclosing(d, Prism::ClassNode)) && %i[IO File Dir Stat].include?(c.name) && c.slice.include?("def #{PREFIX}library")

    def maker(c)
      as = c.arguments&.arguments.to_a.dup
      raise GiveUp if (as.empty? && !%i[now new].include?(c.name)) || c.block || c.safe_navigation? || as.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a) }

      zone = as.last.is_a?(Prism::KeywordHashNode) ? zone_of(as.pop) : nil
      if as.empty? && %i[now new].include?(c.name)
        @helpers.push(:now, :offset)
        @edits[c] = -> { "Time__sr.now(#{zone ? offset(zone) : "nil"})" }
        return
      end
      raise GiveUp if as.empty? || c.name == :now || (zone && !%i[at new].include?(c.name))
      return parser(c, as) if PARSERS.key?(c.name)

      splat = as.any?(Prism::SplatNode)
      raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) && a.expression.nil? }

      # `[*xs]` は、代わりのクラスが to_a を持つと OperandPass が読まないので、ここで直す
      list = -> { splat ? splat_array_text(as) : "[#{as.map { |a| text(a) }.join(", ")}]" }
      @edits[c] = case MAKERS[c.name]
                  when :at
                    if splat || as.size > 1 then -> { "Time__sr.at_list(#{list.call}, #{zone ? offset(zone) : ":keep"})" }
                    else -> { "Time__sr.at(#{text(as[0])}, #{zone ? offset(zone) : ":keep"})" }
                    end
                  when :make then -> { "Time__sr.make(#{list.call}, #{zone ? text(zone) : "nil"})" }
                  else -> { "Time__sr.#{MAKERS[c.name]}(#{list.call})" }
                  end
    end

    def parser(c, as)
      raise GiveUp unless @library.any? && as.size == 1 && !as[0].is_a?(Prism::SplatNode)

      @edits[c] = -> { "Time__sr.#{PARSERS[c.name]}(#{text(as[0])})" }
    end

    def offset(zone) = "Time__sr.offset(#{text(zone)})"

    def zone_of(hash)
      a = hash.elements
      raise GiveUp unless a.size == 1 && a[0].is_a?(Prism::AssocNode) && a[0].key.is_a?(Prism::SymbolNode) && a[0].key.unescaped == "in" && !a[0].value.is_a?(Prism::ImplicitNode)

      a[0].value
    end

    # --- 代わりのクラスの文面 ---

    def definitions
      lib = TimePass.library
      own, helpers = closure(lib)
      stubs = (TimePass.missing & mentioned).map { |m| "def #{m}(*xs) = #{PREFIX}out_of_model(\"Time##{m}\")" }
      "class #{NAME}; include Comparable; #{(own + stubs).join("; ")}; end; module Time__sr; #{helpers.join("; ")}; end;"
    end

    # 使うメソッドと、そこから呼ぶメソッドの定義
    def closure(lib)
      queue = lib[:Time__sr_v].keys.select { |m| mentioned.include?(m) || ALWAYS.include?(m) }.reject { MAIL.include?(_1) && @library.empty? }.map { [:Time__sr_v, _1] }
      queue += @edits.keys.grep(Prism::CallNode).flat_map { |c| helpers_of(c) }.map { [:Time__sr, _1] }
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
      lib.map { |c, defs| defs.filter_map { |m, d| m == :here && local? ? "def self.here = #{PREFIX}zone" : LibraryPass.one_line(d.slice) if seen[[c, m]] } }
    end

    # 代わりのクラスの定義の中の、Time のメソッドの呼び出しか
    def inner_call?(n) = n.receiver.nil? || n.name.start_with?(PREFIX)

    def helpers_of(c)
      return [] unless c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Time

      MAKERS[c.name] == :at ? %i[at at_list offset] : [MAKERS[c.name] || PARSERS[c.name]].compact
    end

    # 文面に出てくる、呼び出しうる名前
    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then [n.name]
        when Prism::CallOperatorWriteNode then [n.read_name]
        when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::IndexOperatorWriteNode then [n.binary_operator]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A(?:[a-zA-Z_]\w*[?!=]?|[-+])\z/) ? [n.unescaped.to_sym] : []
        when Prism::HashPatternNode then [:deconstruct_keys]
        else []
        end
      }.uniq
    end
  end
end
