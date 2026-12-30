# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_libraries"

module SourceRewrite
  # `SizedQueue`・`ConditionVariable`・`Monitor` と、意味論の Queue・Mutex にない使い方（docs/decisions/2026-12-25-sync-classes.md）。
  #
  #   q = SizedQueue.new(1); q << 1; q.push(2, timeout: 0.1)
  #   → q = Thread__sr_SizedQueue.new(1); __sr_sync_shl(q, 1); __sr_sync_push(q, 2, 1, false, 0.1)
  #
  # 代わりのクラスは harness/library_sources/sync.rb。スレッドが1本だけ動いているときの挙動を写し、ほかのスレッドを待つところは対象外で止める。
  # スレッドがいくつもあるファイルでは、この後の ThreadPass が、代わりのクラスを自作のクラスと同じに調べる（独立なスレッドは使えない）。
  class SyncPass < Pass
    include Prelude
    include ShownNames
    include ValuedPrint

    NAMES = { Mutex: "Thread__sr_Mutex", Queue: "Thread__sr_Queue", SizedQueue: "Thread__sr_SizedQueue", ConditionVariable: "Thread__sr_ConditionVariable",
              Monitor: "Monitor", MonitorMixin: "MonitorMixin" }.freeze
    # Thread の中にあるもの
    SCOPED = %i[Mutex Queue SizedQueue ConditionVariable].freeze
    # 意味論が持つもの。ほかで足りないときだけ代わりのクラスにする
    MODELED = %i[Mutex Queue].freeze
    ASKS = %i[is_a? kind_of? instance_of? === == != equal? include?].freeze
    TIMED = { pop: "pop", shift: "pop", deq: "pop", push: "push", enq: "push", :<< => "push" }.freeze
    HELD = %i[lock unlock try_lock locked? owned? synchronize wait enter exit try_enter new_cond mon_enter mon_exit mon_try_enter try_mon_enter mon_synchronize mon_locked? mon_owned? mon_check_owner].freeze
    # 組み込みと違うもの（Queue は凍らせることも複製もできず、Mutex は凍っていても使える）
    COPIES = %i[freeze dup clone].freeze
    # 代わりのクラスの中の作りが見えるか、どのメソッドを呼ぶか決まらないもの
    HIDDEN = /\b(?:instance_variables|instance_variable_get|instance_variable_set|instance_variable_defined\?|Marshal|ObjectSpace|instance_methods|public_methods|methods|instance_method|method_defined\?|define_method|undef_method|remove_method|class_eval|instance_eval|instance_exec|refine|Ractor|Timeout|handle_interrupt|binding|mon_initialize|wait_for_cond|trap|clock_gettime|Time|extend\s*\(?\s*MonitorMixin)(?![\w])|:<<|:(?:freeze|dup|clone)\b|\bdef\s+(?:self\.)?respond_to\?/n

    def self.library
      @library ||= Prism.parse(File.read(File.join(__dir__, "library_sources", "sync.rb"), encoding: "UTF-8")).value.statements.body.to_h do |n|
        [n.constant_path.slice, ["#{n.is_a?(Prism::ModuleNode) ? "module" : "class"} #{n.constant_path.slice}#{" < #{n.superclass.slice}" if n.is_a?(Prism::ClassNode) && n.superclass}", n.body.body.to_h { |d| [d.name, d] }]]
      end
    end

    private

    def plan
      uses = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| sync_constant(n) }
      timed = @nodes.grep(Prism::CallNode).select { |n| timed?(n) }
      used = uses.map { |n| sync_constant(n) }.uniq
      # 意味論の Mutex・Queue を、長い名前で書いたもの
      uses.each { |n| @edits[n] = -> { n.name.to_s } if n.is_a?(Prism::ConstantPathNode) && MODELED.include?(n.name) }
      return if used.empty? || ((used - MODELED).empty? && timed.empty? && !asks?(uses))

      check(used)
      replaced = used - MODELED
      replaced << :Queue if used.include?(:SizedQueue) || timed.any? || asked?(uses, :Queue) || own_items?(uses)
      replaced << :Mutex if asked?(uses, :Mutex) || sleeps? || (used.include?(:ConditionVariable) && mentioned.include?(:wait))
      # 持ち主はスレッドではなく Fiber ごと
      raise GiveUp if code.match?(/\bFiber\b/n) && (replaced & %i[Mutex Monitor MonitorMixin]).any? && (mentioned & HELD).any?

      uses.each { |n| @edits[n] = -> { NAMES.fetch(sync_constant(n)) } if replaced.include?(sync_constant(n)) }
      timed.each { |n| timed_call(n) }
      shovels if replaced.include?(:Queue)
      copies
      mixin_supers if replaced.include?(:MonitorMixin)
      @nodes.grep(Prism::CallNode).each { |n| @edits[n] = -> { "" } if n.name == :require && n.receiver.nil? && n.arguments&.arguments.to_a.map(&:slice).then { |as| as.size == 1 && as[0].match?(/\A["']monitor["']\z/) } && @root.statements.body.include?(n) }
      @renamed = replaced.uniq & SCOPED
      # `m.new_cond` の値と、その signal・broadcast の値
      @renamed |= [:ConditionVariable] if (replaced & %i[Monitor MonitorMixin]).any? && mentioned.include?(:new_cond)
      names if @renamed.any?
      prepend_definitions { definitions(replaced.uniq) }
    end

    # クラスの値が入っているかもしれない `"#{x}"` は、文字列にしてから名前を戻す
    def hidden_names!
      @nodes.each do |n|
        # `xs << x` が文字列にするのは、出力先だけ
        next @edits[n] = -> { inner(n) } if n.is_a?(Prism::CallNode) && n.name == :<< && !@edits[n] && !code.match?(/\$|\bSTD|IO\b|File/n)
        next if @edits[n] || plain?(n) || !texted?(n) || !@parent[@parent[n]].is_a?(Prism::EmbeddedStatementsNode)

        shown(n, "(#{inner(n)}).to_s")
      end
      super
    end

    def class_value?(n) = @renamed.include?(sync_constant(n))

    def back = ".gsub(\"#{PREFIX}\", \"::\")"

    # `Mutex`・`Thread::Mutex`・`::Mutex` なら、その名前
    def sync_constant(n)
      case n
      when Prism::ConstantReadNode then NAMES.key?(n.name) && !@parent[n].is_a?(Prism::ConstantPathNode) ? n.name : nil
      when Prism::ConstantPathNode
        return nil unless NAMES.key?(n.name)

        n.parent.nil? || (SCOPED.include?(n.name) && n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == :Thread) ? n.name : nil
      end
    end

    def arguments(n) = n.arguments&.arguments || []

    # `q.pop(timeout: 1)`
    def timed?(n)
      return false unless n.is_a?(Prism::CallNode) && n.receiver && TIMED.key?(n.name)

      k = arguments(n).last
      k.is_a?(Prism::KeywordHashNode) && k.elements.size == 1 && k.elements[0].is_a?(Prism::AssocNode) && k.elements[0].key.slice == "timeout:"
    end

    def asked?(uses, name) = uses.any? { |n| sync_constant(n) == name && asking?(n) }

    def asks?(uses) = MODELED.any? { |k| asked?(uses, k) } || own_items?(uses) || (uses.any? { |n| sync_constant(n) == :Mutex } && sleeps?)

    # 定数を `Mutex.new` のほかに使うか
    def asking?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode) || (up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && %i[=== == superclass ancestors].include?(up.name))

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && ASKS.include?(c.name)
    end

    # `Queue.new(1..3)` のように、Array でないかもしれないものを渡すか
    def own_items?(uses)
      uses.any? do |n|
        up = @parent[n]
        sync_constant(n) == :Queue && up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.name == :new && arguments(up).any? { |a| !a.is_a?(Prism::ArrayNode) }
      end
    end

    # `m.sleep(0.1)`
    def sleeps? = @nodes.grep(Prism::CallNode).any? { |n| n.name == :sleep && n.receiver && n.receiver.slice != "Kernel" }

    def check(used)
      raise GiveUp if code.match?(HIDDEN)

      @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathNode, Prism::CallNode).each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          raise GiveUp if (used.include?(n.name) && !apart?(n.constant_path)) || (n.is_a?(Prism::ClassNode) && n.superclass && sync_constant(n.superclass))
          raise GiveUp if includes_mixin?(n) && bare_initialize?(n)
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode then raise GiveUp if NAMES.key?(n.name)
        when Prism::ConstantPathNode then raise GiveUp if NAMES.key?(n.name) && !sync_constant(n) && !apart?(n)
        when Prism::CallNode
          # `q.pop(**o)`
          raise GiveUp if n.receiver && TIMED.key?(n.name) && !timed?(n) && arguments(n).last.is_a?(Prism::KeywordHashNode) && @nodes.grep(Prism::DefNode).none? { |d| d.name == n.name }
        end
      end
    end

    # `class Thread::Monitor` が作る、組み込みの Monitor と別の定数か。Thread の本体を開くファイルでは、短い名前でも読めるので数えない。
    # 定義より前に書いた所は、まだない定数を読むかもしれない
    def apart?(n)
      return false unless n.is_a?(Prism::ConstantPathNode) && !SCOPED.include?(n.name) && n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == :Thread

      opened = @nodes.of(Prism::ClassNode, Prism::ModuleNode)
      return false if opened.any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.slice.match?(/\A(?:::)?Thread\z/) }

      first = @root.statements.body.find { |c| c.is_a?(Prism::ClassNode) && c.constant_path.slice == n.slice }
      !first.nil? && first.location.start_offset <= n.location.start_offset
    end

    def includes_mixin?(c)
      c.body.is_a?(Prism::StatementsNode) && c.body.body.any? { |s| s.is_a?(Prism::CallNode) && s.name == :include && arguments(s).any? { |a| sync_constant(a) == :MonitorMixin } }
    end

    # MonitorMixin の initialize を呼ばない initialize があるか
    def bare_initialize?(c)
      c.body.body.any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }
    end

    # `include MonitorMixin` したクラスの initialize の `super()`。上のクラスがなければ、ロックを用意するだけ（代わりのモジュールでは、使うときに作る）
    def mixin_supers
      @nodes.grep(Prism::ClassNode).select { |c| c.superclass.nil? && includes_mixin?(c) }.each do |c|
        others = c.body.body.select { |s| s.is_a?(Prism::CallNode) && s.name == :include }.flat_map { |s| arguments(s) }.reject { |a| sync_constant(a) == :MonitorMixin }
        next unless others.all? { |a| %w[Comparable Enumerable].include?(a.slice) }

        c.body.body.select { |d| d.is_a?(Prism::DefNode) && d.name == :initialize && d.receiver.nil? }.each do |d|
          descendants(d).each do |x|
            bare = x.is_a?(Prism::SuperNode) ? x.arguments.nil? && x.block.nil? : x.is_a?(Prism::ForwardingSuperNode) && x.block.nil? && d.parameters.nil?
            @edits[x] = -> { "nil" } if bare
          end
        end
      end
    end

    def timed_call(n)
      as = arguments(n)[0..-2]
      kind = TIMED.fetch(n.name)
      raise GiveUp if n.safe_navigation? || n.block || as.any?(Prism::SplatNode) || heredocs_in?(n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name }
      raise GiveUp if kind == "pop" ? as.size > 1 : !as.size.between?(1, 2)

      value = arguments(n).last.elements[0].value
      @helpers = (@helpers || []) | [kind]
      @edits[n] = lambda do
        flag = kind == "pop" ? as[0] : as[1]
        count = kind == "pop" ? [] : [text(as[0]), as.size.to_s]
        "#{PREFIX}sync_#{kind}(".b + [text(n.receiver), *count, flag ? text(flag) : "false", text(value)].join(", ".b) + ")".b
      end
    end

    # `q << x`。代わりのクラスは `<<` を持たない
    def shovels
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :<< && n.receiver && !@edits[n] && ![Prism::ArrayNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::SelfNode].any? { |k| n.receiver.is_a?(k) }
        raise GiveUp if arguments(n).size != 1 || n.safe_navigation? || n.block || heredocs_in?(n) || arguments(n)[0].is_a?(Prism::SplatNode)

        @helpers = (@helpers || []) | ["shl"]
        @edits[n] = -> { "#{PREFIX}sync_shl(".b + text(n.receiver) + ", ".b + text(arguments(n)[0]) + ")".b }
      end
    end

    # `x.freeze`・`x.dup`
    def copies
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && COPIES.include?(n.name) && n.receiver && !constant?(n.receiver) && !n.receiver.is_a?(Prism::InterpolatedStringNode) && !n.receiver.is_a?(Prism::ArrayNode)
        raise GiveUp if n.arguments || n.safe_navigation? || n.block || heredocs_in?(n)

        @helpers = (@helpers || []) | ["same"]
        r = n.receiver
        was = @edits[r]
        @edits[r] = -> { "#{PREFIX}sync_same(".b + (was ? instance_exec(&was) : inner(r)) + ")".b }
      end
    end

    # 例外のクラスは、代わりのクラスではない
    def class_value(n)
      return if n.is_a?(Prism::CallNode) && (rescue_variable?(n.receiver) || (n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name == :$!))

      super
    end

    HELPERS = {
      "pop" => "def __sr_sync_pop(q, n, t) = q.is_a?(Thread__sr_Queue) ? q.__sr_pop(n, t) : __sr_out_of_model(\"timeout: given to something other than a Queue\")",
      "push" => "def __sr_sync_push(q, x, c, n, t) = q.is_a?(Thread__sr_Queue) ? q.__sr_push(x, c, n, t) : __sr_out_of_model(\"timeout: given to something other than a Queue\")",
      "shl" => "def __sr_sync_shl(q, x) = q.is_a?(Thread__sr_Queue) ? q.push(x) : (q << x)",
      "same" => "def __sr_sync_same(x) = __SR_ANY__ ? __sr_out_of_model(\"freeze, dup or clone of a Queue, Mutex or Monitor\") : x"
    }.freeze

    OWNERS = { "me" => "def __sr_me = __sr_out_of_model(\"the running Thread\")", "alive" => "def __sr_alive(t) = __sr_out_of_model(\"the state of a Thread\")" }.freeze

    # --- 定義 ---

    # replaced のクラスと、そこから使うクラスの、使うメソッドだけの定義
    def definitions(replaced)
      lib = SyncPass.library
      names = mentioned + %i[__sr_library initialize __sr_pop __sr_push] + (@helpers&.include?("shl") ? [:push] : [])
      keep = {}
      classes = replaced.map { NAMES.fetch(_1) }
      loop do
        before = keep.dup
        classes |= classes.filter_map { |c| lib[c][0][/< (\w+)/, 1] }
        classes.each { |c| keep[c] = lib[c][1].keys & names }
        used = keep.flat_map { |c, ms| ms.map { |m| lib[c][1][m] } }
        names |= used.flat_map { |d| calls(d) }
        classes |= used.flat_map { |d| constants(d) }
        break if keep == before
      end
      text = lib.keys.filter_map { |c| "#{lib[c][0]}; #{keep[c].map { |m| LibraryPass.one_line(lib[c][1][m].slice) }.join("; ")}; end" if keep[c]&.any? }.join("; ")
      # to_a を書いていないファイルでは、Queue.new に渡した知らない値は対象外で止める。読み方が分かれる respond_to? を入れない
      text = text.gsub("xs.respond_to?(:to_a)", "false") unless code.match?(/\bto_a\b/n)
      threads = code.match?(/\bThread\s*\.\s*(?:new|start|fork|current)\b/n)
      owners = %w[me alive].select { |k| text.include?("__SR_#{k.upcase}__") }
      text = text.gsub("__SR_ME__", threads ? "#{PREFIX}me" : "true").gsub("__SR_ALIVE__", threads ? "#{PREFIX}alive(@owner)" : "true")
      # スレッドがあるファイルでは、ThreadPass がこの2つの本体を、動いているスレッドとその状態にする
      text = [*(owners.map { |k| OWNERS.fetch(k) } if threads), text].join("; ")
      helpers = (@helpers || []).map { |h| HELPERS.fetch(h).gsub("__SR_ANY__") { (keep.keys - %w[Sync__sr MonitorMixin]).select { |c| c != "Thread__sr_SizedQueue" }.map { |c| "x.is_a?(#{c})" }.join(" || ") } }
      [text, *helpers].join("; ") + ";"
    end

    def constants(d) = descendants(d).grep(Prism::ConstantReadNode).map { _1.name.to_s } & SyncPass.library.keys

    def calls(d) = descendants(d).grep(Prism::CallNode).map(&:name)

    # 文面に出てくる、呼び出しうる名前
    def mentioned
      @mentioned ||= @nodes.flat_map { |n|
        case n
        when Prism::CallNode then [n.name]
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode then [n.read_name, n.write_name]
        when Prism::CallTargetNode then [n.name]
        when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? && n.unescaped.match?(/\A[a-zA-Z_]\w*[?!=]?\z/) ? [n.unescaped.to_sym, :"#{n.unescaped}="] : []
        else []
        end
      }.uniq
    end
  end
end
