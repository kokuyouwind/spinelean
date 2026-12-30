# frozen_string_literal: true

module SourceRewrite
  # Fiber の、`resume` と `Fiber.yield` のほかの切り替え方と、いまの Fiber を見る書き方（docs/decisions/2026-12-25-fiber-control.md）。
  #
  # - `Fiber.current`・`Fiber[:k]`・`Fiber#storage`・`blocking?`・`Fiber.blocking { … }`・`Fiber.new(blocking: …, storage: …)`
  # - `f.raise(…)`・`f.kill`: 止まっている `Fiber.yield` のところで、例外を起こす
  # - `f.transfer(…)`: 本体の中に書いてあるものは、`Fiber.yield` と同じにそこで区切る
  #
  # 1回の `resume`（か、main での `transfer`）が、その中で移っていく Fiber を順に動かす。その持ち主が `$__sr_frame`。
  # 移った先が終わるか、持ち主に移ると、持ち主の続きを動かす。
  module FiberControl
    # どれかを使うファイルでは、状態を細かく持つほうの代わりのクラスにする
    CONTROLS = %i[transfer kill storage blocking?].freeze
    CLASS_METHODS = %i[current [] []= blocking? blocking scheduler current_scheduler].freeze

    private

    def control?
      return @control unless @control.nil?

      @control = @passed || @stray&.any? || threads? || @nodes.any? { |n| n.is_a?(Prism::CallNode) && (control_call?(n) || (fiber?(n) && n.arguments)) || compound?(n) }
    end

    # `Fiber[:k] ||= v` など
    def compound?(n) = !n.is_a?(Prism::CallNode) && n.respond_to?(:receiver) && fiber_const?(n.receiver)

    # ThreadPass が置いた代わりのクラス
    def threads? = @nodes.grep(Prism::ClassNode).any? { |n| n.constant_path.slice == "Thread" && n.slice.b.start_with?("class Thread; def __sr_library".b) }

    def control_call?(n) = n.receiver && (fiber_const?(n.receiver) ? CLASS_METHODS.include?(n.name) : CONTROLS.include?(n.name) || n.name == :raise)

    # 区切れない `Fiber.yield` は、動いたら対象外で止める。resume されていない Fiber なら、例外は決まっている
    def place_or_refuse(y)
      loops = @loops.dup
      place(y)
    rescue GiveUp
      @loops = loops
      raise if y.block || arguments(y).any?(Prism::ForwardingArgumentsNode)

      (@stray ||= {}.compare_by_identity)[y] = true
      @edits[y] = -> { "Fiber.#{PREFIX}yield(".b + arguments(y).map { |a| text(a) }.join(", ".b) + ")".b }
    end

    # 本体に直接書いてある（か、扱えるループの中の）transfer
    def place_transfers
      @transfers = {}.compare_by_identity
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :transfer && n.receiver && inside_body?(n)

        loops = @loops.dup
        begin
          place(n)
          @transfers[n] = true
        rescue GiveUp
          # 動かしたとき、対象外で止まる
          @loops = loops
        end
      end
    end

    def check_control(fibers)
      return unless control?

      thread_bodies if threads?
      raise GiveUp if defined_names.any? { |x| CONTROLS.include?(x) || x == :raise }

      fibers.each { |n| options(n) }
      @nodes.grep(Prism::CallNode).each { |n| control_edit(n) if control_call?(n) && !@transfers[n] }
      # `f&.raise`・`&:kill`・`Fiber[:k] += 1`
      raise GiveUp if @nodes.grep(Prism::BlockArgumentNode).any? { |n| n.expression.is_a?(Prism::SymbolNode) && (CONTROLS.include?(n.expression.unescaped.to_sym) || n.expression.unescaped == "raise") }

      @nodes.each { |n| storage_update(n) if compound?(n) }
    end

    # スレッドは、どれも自分の main の Fiber を持つ。代わりのクラスが本体を動かすところを包む
    def thread_bodies
      steps = @nodes.grep(Prism::CallNode).select { |n| n.name == :call && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name == :step && enclosing(n, Prism::DefNode) && enclosing(n, Prism::ClassNode)&.constant_path&.slice == "Thread" }
      # 後で動かす本体は、作ったときの storage を写せない
      raise GiveUp if steps.size != 1 || code.include?("def #{PREFIX}start;".b) && @nodes.of(Prism::CallNode, Prism::IndexOrWriteNode).any? { |n| (n.is_a?(Prism::CallNode) && control_call?(n) || n.is_a?(Prism::IndexOrWriteNode)) && (fiber_const?(n.receiver) || n.name == :storage) }

      @edits[steps[0]] = -> { "#{PREFIX}fiber_thread(step)".b }
    end

    def control_edit(n)
      as = arguments(n)
      raise GiveUp if n.safe_navigation? || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || n.block.is_a?(Prism::BlockArgumentNode)

      own = fiber_const?(n.receiver)
      if n.name == :raise
        raise GiveUp if n.block

        # このファイルの例外クラスは、ここで作る（値になったクラスは、意味論の raise が受け取らない）
        own = as[0].is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { |c| c.constant_path.slice == as[0].slice }
        raise GiveUp if own && (as.size > 2 || as.any?(Prism::SplatNode) || defined_names.include?(:exception))

        made = -> { own ? [text(as[0]) + ".new(".b + as.drop(1).map { |a| text(a) }.join + ")".b] : as.map { |a| text(a) } }
        @edits[n] = -> { "#{PREFIX}fiber_raise(".b + [text(n.receiver), *made.call].join(", ".b) + ")".b }
      elsif own && n.name == :[]
        raise GiveUp if as.size != 1 || as[0].is_a?(Prism::SplatNode)

        @edits[n] = -> { "Fiber.#{PREFIX}get(".b + text(as[0]) + ")".b }
      elsif own && n.name == :[]=
        raise GiveUp if as.size != 2 || as.any?(Prism::SplatNode)

        @edits[n] = -> { "Fiber.#{PREFIX}set(".b + text(as[0]) + ", ".b + text(as[1]) + ")".b }
      elsif own && n.name == :blocking
        raise GiveUp unless n.block.is_a?(Prism::BlockNode) && as.empty?
      end
    end

    # `Fiber[:k] ||= v`・`Fiber[:k] += v`
    def storage_update(n)
      as = n.respond_to?(:arguments) ? arguments(n) : []
      raise GiveUp unless as.size == 1 && constant?(as[0])

      k = as[0].slice.b
      get = "Fiber.#{PREFIX}get(#{k})".b
      set = ->(v) { "Fiber.#{PREFIX}set(#{k}, ".b + v + ")".b }
      @edits[n] =
        case n
        when Prism::IndexOrWriteNode then -> { "(#{get} || ".b + set[text(n.value)] + ")".b }
        when Prism::IndexAndWriteNode then -> { "(#{get} && ".b + set[text(n.value)] + ")".b }
        when Prism::IndexOperatorWriteNode then -> { set["#{get} #{n.binary_operator} (".b + text(n.value) + ")".b] }
        else raise GiveUp
        end
    end

    # `Fiber.new(blocking: b, storage: s)` の [b, s]（書いていないものは既定の値）
    def options(n)
      as = arguments(n)
      return [nil, nil] if as.empty?
      raise GiveUp unless as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && as[0].elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.is_a?(Prism::ImplicitNode) }

      pairs = as[0].elements.to_h { |e| [e.key.unescaped, e.value] }
      raise GiveUp if pairs.size != as[0].elements.size || !(pairs.keys - %w[blocking storage]).empty? || pairs.values.any? { |v| !read_only?(v) && !v.is_a?(Prism::HashNode) }

      # 書き換えた後は blocking、storage の順に計算する。ブロックがないときの例外は、その前に起こす
      s = pairs["storage"]
      raise GiveUp if s && !read_only?(s) && (pairs.keys[0] == "storage" && pairs["blocking"] && !constant?(pairs["blocking"]) || !n.block.is_a?(Prism::BlockNode))

      [pairs["blocking"], s]
    end

    # `Fiber.new(&f)`。f の中に `Fiber.yield` があれば、place が止める
    def check_passed(passed)
      @passed = passed.any?
      passed.each { |n| raise GiveUp if n.block && (n.block.expression.nil? || n.block.expression.is_a?(Prism::SymbolNode) || heredocs_in?(n)) }
    end

    def passed_machine(n)
      "Fiber.new(#{PREFIX}fiber_body(".b + (n.block ? text(n.block.expression) : "nil".b) + ")".b + option_text(n) + ")".b
    end

    def body_text(stop)
      "def #{PREFIX}fiber_body(f); raise(ArgumentError, \"tried to create Proc object without a block\") if f.nil?; #{stop["Fiber.new with a block that is not a Proc"]} unless f.is_a?(Proc); " \
        "proc { |v, as, err| [false, f.call(*as)] }; end; "
    end

    def option_text(n)
      b, s = options(n)
      return "" if b.nil? && s.nil?

      ", ".b + (b ? text(b) : "false".b) + (s ? ", ".b + text(s) : "".b)
    end

    # 本体の中の `x.transfer(v)`
    def transferred(n, dest)
      raise GiveUp if n.safe_navigation? || n.block

      to = value(n.receiver)
      list = var
      emit("#{list} = #{listed(arguments(n))}")
      emit("#{PREFIX}fiber_target(#{to})")
      after = label
      emit("#{PREFIX}out#{@m.id} = [nil, #{list}, #{to}]")
      go(after)
      start(after)
      thrown
      emit("#{dest} = #{PREFIX}v#{@m.id}") if dest
    end

    # 引数の並びを配列にした文面
    def listed(as)
      raise GiveUp if as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && cut?(a)) }

      list = as.any? { |a| cut?(a) } ? as.map { |a| a.is_a?(Prism::SplatNode) ? text(a) : value(a) } : as.map { |a| text(a) }
      "[#{list.map { |x| x.dup.force_encoding("UTF-8") }.join(", ")}]"
    end

    # 続きを、渡された例外で始める
    def thrown = control? && emit("raise(#{PREFIX}err#{@m.id}) if #{PREFIX}err#{@m.id}")

    def kills? = @nodes.grep(Prism::CallNode).any? { |n| n.name == :kill }

    def control_text(stop)
      f = "$#{PREFIX}fiber"
      frame = "$#{PREFIX}frame"
      root = "$#{PREFIX}fiber_root"
      err = ->(why) { "raise(FiberError, \"#{why}\")" }
      frozen = code.match?(/freeze/n) ? "#{stop["resume of a frozen Fiber"]} if frozen?; " : ""
      out = +"class FiberError < StandardError; end; class FiberKill#{PREFIX}end < Exception; end; class Fiber; def __sr_library = nil; "
      # state は 0: まだ動かしていない、1: 動いているか、ほかの Fiber を resume している、2: 終わった、3: Fiber.yield で止まっている、4: transfer で移っていった
      out << "def initialize(step, blocking = false, storage = true); @step = step; @state = 0; @owner = false; @linked = false; @killed = false; @root = #{root}; @blocking = blocking ? true : false; " \
             "@storage = true == storage ? (#{f}.nil? ? nil : #{f}.#{PREFIX}storage_copy) : #{PREFIX}fiber_storage(storage); end; "
      across = "#{err["fiber called across threads"]} unless @root.equal?(#{root}); "
      # この Thread を作って待っているスレッドの、いま動いている Fiber か。main の Fiber も state は 1 だが、だれも resume していない
      outer = threads? ? "$#{PREFIX}fiber_outers.any? { |x| x.equal?(self) }" : "false"
      out << "def #{PREFIX}storage = @storage; def #{PREFIX}storage_copy = @storage.nil? ? nil : @storage.dup; def #{PREFIX}storage_made = @storage ||= {}; def #{PREFIX}state = @state; def #{PREFIX}main; @root = self; end; def #{PREFIX}state_is(s); @state = s; end; "
      out << "def #{PREFIX}waiting? = @owner && !self.equal?(#{frame}); "
      # 1回、次に止まるところまで動かす
      out << "def #{PREFIX}go(as, err); before = #{f}; #{f} = self; @state = 1; done = false; " \
             "begin; out = @step.call(as.size > 1 ? as : as[0], as, err); done = true; ensure; #{f} = before; @state = 2 unless done; end; " \
             "@state = out[0].nil? ? 4 : (out[0] ? 3 : 2); out; end; "
      # 移った先が終わったとき、CRuby は main から resume をたどった先に戻る。間に transfer で移った Fiber の resume があると、
      # それは持ち主ではなく、もっと外で待っている Fiber になる
      out << "def #{PREFIX}linked? = @linked; def #{PREFIX}back; #{stop["the end of a Fiber that returns outside the current resume"]} unless @linked; end; "
      # self を持ち主として、cur から動かす。返す値は [true, 値] か [false, 例外]
      out << "def #{PREFIX}frame(cur, as, err); own = self.equal?(#{root}); was = #{frame}; " \
             "@linked = own || #{f}.equal?(#{root}) || (#{f}.equal?(was) && was.#{PREFIX}linked?); #{frame} = self; @owner = true; result = nil; " \
             "while result.nil?; failure = nil; out = nil; " \
             "begin; out = cur.#{PREFIX}go(as, err); rescue Exception => e; failure = e; end; err = nil; " \
             "if failure; if own || cur.equal?(self); result = [false, failure]; else; #{PREFIX}back; cur = self; as = []; err = failure; end; " \
             "elsif out[0].nil?; as = out[1]; cur = out[2]; result = [true, as.size > 1 ? as : as[0]] if own && cur.equal?(self); " \
             "elsif out[0] || own || cur.equal?(self); result = [true, out[1]]; " \
             "else; #{PREFIX}back; as = [out[1]]; cur = self; end; end; " \
             "@owner = false; #{frame} = was; raise(result[1]) unless result[0]; result[1]; end; "
      # ほかの Fiber に resume された（main でない）Fiber は、まだ戻る先を持っている
      out << "def #{PREFIX}resumable; #{frozen}#{err["attempt to resume a terminated fiber"]} if @state == 2; " \
             "#{err["attempt to resume the current fiber"]} if #{f}.equal?(self); " \
             "#{err["attempt to resume a resumed fiber (double resume)"]} if @owner && !self.equal?(#{root}); " \
             "#{err["attempt to resume a transferring fiber"]} if @state == 4 || #{outer}; #{err["attempt to resume a resuming fiber"]} if @state == 1; #{across}end; "
      out << "def resume(*as); #{PREFIX}resumable; #{PREFIX}frame(self, as, nil); end; "
      out << "def #{PREFIX}enter; #{frozen}#{err["attempt to transfer to a yielding fiber"]} if @state == 3; " \
             "#{err["attempt to transfer to a resuming fiber"]} if @state == 1 && !self.equal?(#{f}) && !#{outer}; #{across}#{err["dead fiber called"]} if @state == 2; " \
             "#{stop["Fiber#transfer to a Fiber that waits outside a resume"]} if #{PREFIX}waiting?; self; end; "
      out << "def #{PREFIX}from_root(to, as, err); #{stop["Fiber#transfer in a method or a block that a Fiber calls"]} unless self.equal?(#{f}); " \
             "@state = 4; begin; #{PREFIX}frame(to, as, err); ensure; @state = 1; end; end; "
      out << "def transfer(*as); return (as.size > 1 ? as : as[0]) if self.equal?(#{f}); #{PREFIX}enter; #{root}.#{PREFIX}from_root(self, as, nil); end; " if named?(:transfer)
      if named?(:raise)
        out << "def #{PREFIX}raise(e); #{stop["Fiber#raise on the Fiber that runs in another Thread"]} if @state == 1 && !@root.equal?(#{root}); #{across}return #{root}.#{PREFIX}from_root(self, [], e) if @state == 4 && !#{PREFIX}waiting?; " \
               "#{stop["Fiber#raise on a Fiber that waits for another Fiber"]} if @state != 3; #{PREFIX}frame(self, [], e); end; "
      end
      if kills?
        out << "def kill; return false if @killed; @killed = true; if @state == 0; @state = 2; end; return self if @state == 2; #{stop["Fiber#kill from another Thread"]} unless @root.equal?(#{root}); #{stop["Fiber#kill on a running Fiber"]} if @state != 3; " \
               "begin; #{PREFIX}frame(self, [], FiberKill#{PREFIX}end.new); rescue FiberKill#{PREFIX}end; nil; end; " \
               "#{stop["Fiber.yield after Fiber#kill"]} if @state != 2; self; end; "
      end
      out << "def storage; raise(ArgumentError, \"Fiber storage can only be accessed from the Fiber it belongs to\") unless self.equal?(#{f}); #{PREFIX}storage_copy; end; " if named?(:storage)
      out << "def alive? = @state != 2; def blocking? = @blocking; def #{PREFIX}blocking_is(b); @blocking = b; end; "
      out << "def inspect = #{stop["a Fiber shown as a String"]}; "
      out << "def self.#{PREFIX}yield(*as); #{PREFIX}fiber_yielding(nil); #{stop["Fiber.yield in a method or a block that a Fiber calls"]}; end; def self.current = #{f}; def self.blocking? = #{f}.blocking? ? 1 : false; def self.scheduler = nil; def self.current_scheduler = nil; "
      out << "def self.#{PREFIX}get(k); k = #{PREFIX}fiber_key(k); s = #{f}.#{PREFIX}storage; s.nil? ? nil : s[k]; end; " \
             "def self.#{PREFIX}set(k, v); k = #{PREFIX}fiber_key(k); if v.nil?; s = #{f}.#{PREFIX}storage; s.delete(k) unless s.nil?; else; #{f}.#{PREFIX}storage_made[k] = v; end; v; end; "
      if named?(:blocking)
        out << "def self.blocking; f = #{f}; was = f.blocking?; f.#{PREFIX}blocking_is(true); begin; yield f; ensure; f.#{PREFIX}blocking_is(was); end; end; "
      end
      out << "end; "
      out << "def #{PREFIX}fiber_key(k); return k if k.is_a?(Symbol); return k.to_sym if k.is_a?(String); " \
             "#{stop["a Fiber storage key that may be converted"]} unless k.nil? || true == k || false == k || k.is_a?(Integer) || k.is_a?(Float) || k.is_a?(Array); raise(TypeError, k.inspect + \" is not a symbol nor a string\"); end; "
      out << "def #{PREFIX}fiber_storage(h); return nil if h.nil?; #{stop["Fiber.new with this storage"]} unless h.is_a?(Hash) && !h.frozen? && h.keys.all? { |k| k.is_a?(Symbol) }; h.dup; end; "
      out << "def #{PREFIX}fiber_target(t); #{stop["transfer on something other than a Fiber"]} unless t.is_a?(Fiber); t.#{PREFIX}enter; end; " if @transfers.any?
      out << "def #{PREFIX}fiber_yielding(out); #{err["attempt to yield on a not resumed fiber"]} unless #{frame}.equal?(#{f}); out; end; "
      out << raise_text(stop) if named?(:raise)
      out << body_text(stop) if @passed
      out << "def #{PREFIX}fiber_main; #{root} = Fiber.new(nil, true); #{root}.#{PREFIX}state_is(1); #{root}.#{PREFIX}main; #{f} = #{root}; #{frame} = nil; end; "
      if threads?
        out << "def #{PREFIX}fiber_thread(step); was = [#{f}, #{frame}, #{root}]; $#{PREFIX}fiber_outers.push(#{f}); #{PREFIX}fiber_main; begin; step.call; ensure; $#{PREFIX}fiber_outers.pop; #{f} = was[0]; #{frame} = was[1]; #{root} = was[2]; end; end; "
      end
      out << "#{f} = nil; #{frame} = nil; #{root} = nil; #{"$#{PREFIX}fiber_outers = []; " if threads?}#{PREFIX}fiber_main; "
    end

    def named?(name) = @nodes.grep(Prism::CallNode).any? { |n| n.receiver && n.name == name }

    def raise_text(stop)
      "def #{PREFIX}fiber_raise(f, *as); #{stop["raise on something other than a Fiber"]} unless f.is_a?(Fiber); " \
        "#{stop["Fiber#raise with a backtrace"]} if as.size > 2; " \
        "begin; if as.empty?; raise(RuntimeError, \"\"); elsif as.size == 1; raise(as[0]); else; raise(as[0], as[1]); end; rescue Exception => e; error = e; end; raise(error) if error.is_a?(TypeError) && error.message == \"exception class/object expected\"; " \
        "unless f.equal?($#{PREFIX}fiber); raise(FiberError, \"cannot raise exception on unborn fiber\") if f.#{PREFIX}state == 0; f.#{PREFIX}resumable if f.#{PREFIX}state == 2; end; " \
        "raise(error) if f.equal?($#{PREFIX}fiber) ; f.#{PREFIX}raise(error); end; "
    end
  end
end
