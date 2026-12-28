# frozen_string_literal: true

require_relative "source_rewrite_value_constants"

module SourceRewrite
  # どこにも定義のない定数の読み出しを、NameError を起こす式にする（docs/decisions/2026-12-27-class-bodies.md）。
  #
  #   Nope.f(1)              raise(NameError, "uninitialized constant Nope").f(1)
  #   class C < Nope … end   raise(NameError, "uninitialized constant Nope")
  #
  # 上のクラスがない `class C` の文は動かないので、C も定義されないものとして数え直す。
  class MissingConstantPass < ValueConstantPass
    # 組み込みのクラスの中にある定数と、それを持つクラス。このファイルのクラスが継承・include で見ることがある
    CORE_INNER = CORE_NAMES.select { |k| Object.const_defined?(k) && Object.const_get(k).is_a?(Module) && k != :Object }.each_with_object({}) { |k, h| Object.const_get(k).constants.each { |m| (h[m] ||= []) << k } }.freeze
    LOADS = /\b(?:require|require_relative|load|autoload)\b/n

    # 足した `raise(NameError, …)` が、CRuby の起こす例外と見分けられないファイルか
    def raises_names? = !(code.match?(REFUSED) || own_raise? || error_parts_read?(added: false))

    # `Nope.f(1) { … }.g` の全体。受け手で例外になるので、呼び出しは動かない。引数の中で代入する変数は、後で読まれうるので残す
    def whole(n)
      up = @parent[n]
      return n unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !heredocs_in?(up) && descendants(up).none? { |x| x.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) }

      whole(up)
    end

    private

    def plan
      return if !raises_names? || code.match?(LOADS) || twisted?

      # `M__sr_v` は、前の段が書いた、モジュール M の値（source_rewrite_module_values.rb）
      reads = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| read?(n) && !n.name.end_with?("#{PREFIX}v") }
      @dead = {}.compare_by_identity
      loop do
        @defined = definitions
        gone = reads.filter_map { |n| (c = @parent[n]).is_a?(Prism::ClassNode) && c.superclass.equal?(n) && !dead?(n) && !heredocs_in?(c) && (m = lacking(n)) && [c, m] }
        break if gone.empty?

        gone.each { |c, m| @dead[c] = m }
      end
      @dead.each { |c, m| @edits[c] = -> { outside(c, error(m)) + "\n" * c.slice.b.count("\n") } unless dead?(@parent[c]) }
      reads.each do |n|
        next if dead?(n) || later?(n) || mixed_in?(n) || (m = lacking(n)).nil?

        @edits[whole(n)] = -> { error(m) }
        @counter.undefined&.push([n.location.start_line, n.name.to_s, "NameError"])
      end
    end

    # 後ろで定義する名前の、トップレベルでの読み出し。意味論が、読んだときに NameError を起こす
    def later?(n) = n.is_a?(Prism::ConstantReadNode) && whole(n).equal?(n) && @defined.fetch(n.name, []).reject { apart?(_1, n, nil) }.any? { |d| d.is_a?(Prism::ConstantWriteNode) ? start(d) > start(n) : SPACES.include?(d.class) } && scope(n).empty?

    # `include Nope`。クラスの本体の途中で止まる形は、書いたままのほうが直し方を案内できる
    def mixed_in?(n) = (c = @parent[@parent[n]]).is_a?(Prism::CallNode) && %i[include extend prepend].include?(c.name) && !c.receiver.equal?(n)

    # モジュールの本体の文 c の代わりに動く式 e を、本体の外に出す（`module M; end; e; module M; end`）
    def outside(c, e)
      ups = []
      n = c
      until (body = @parent[n]).is_a?(Prism::StatementsNode) && @parent[body].is_a?(Prism::ProgramNode)
        up = @parent[body]
        # 本体のローカル変数は、分けると続かない
        return e unless body.is_a?(Prism::StatementsNode) && SPACES.include?(up.class) && up.locals.empty?

        ups << up
        n = up
      end
      return e if ups.empty?

      "#{"end; " * ups.size}#{e}; #{ups.reverse.map { |u| "#{u.is_a?(Prism::ClassNode) ? "class" : "module"} #{u.constant_path.slice}; " }.join}"
    end

    def error(m) = "raise(NameError, \"uninitialized constant #{m}\")"

    # 読み出しのうち、いちばん外の `A::B::C`。`rescue K` と `defined?` の中は除く
    def read?(n)
      up = @parent[n]
      !(up.is_a?(Prism::ConstantPathNode) || up.is_a?(Prism::ConstantPathWriteNode) || up.is_a?(Prism::RescueNode) || SPACES.include?(up.class) && up.constant_path.equal?(n)) &&
        enclosing(n, Prism::DefinedNode).nil?
    end

    def dead?(n)
      until n.nil?
        return true if @dead.key?(n)

        n = @parent[n]
      end
      false
    end

    # 名前ごとの、定数を定義する文
    def definitions
      @nodes.select { |n| (SPACES.include?(n.class) || n.class.name.match?(/Constant\w*(?:Write|Target)Node/)) && !dead?(n) }.group_by { |n| n.respond_to?(:target) ? n.target.name : SPACES.include?(n.class) ? n.constant_path.name : n.name }
    end

    # n を読むと起きる NameError が言う名前。起きないか、わからなければ nil
    def lacking(n)
      return absent?(n.name, n) ? "#{scope_prefix(n)}#{n.name}" : nil if n.is_a?(Prism::ConstantReadNode)
      return (absent?(n.name, n) ? n.name.to_s : nil) if n.parent.nil?
      return unless [Prism::ConstantReadNode, Prism::ConstantPathNode].include?(n.parent.class)

      m = lacking(n.parent)
      return m if m
      return (absent?(n.name, n) ? n.name.to_s : nil) if n.parent.slice == "Object" && !@defined.key?(:Object)

      p = resolve(n.parent, scope(n))
      # トップレベルの Base より先に、include・継承したものの Base が見つかることがある
      return if p.size == 1 && @defined.fetch(p[0], []).any? { |d| SPACES.include?(d.class) && path(d) != p && !apart?(d, n.parent, nil) }
      # `class C < C::A` を C の中に書けば、親の C は外の C。まだ定義していない C::C ではない
      return if @defined.fetch(p.last, []).select { |d| SPACES.include?(d.class) }.then { |ds| ds.any? { path(_1) != p } && ds.none? { path(_1) == p && start(_1) < start(n) && !(_1.is_a?(Prism::ClassNode) && _1.superclass && descendants(_1.superclass).include?(n)) } }
      return unless @defined[p.last]&.any? { |d| SPACES.include?(d.class) && path(d) == p } || p.size == 1 && core?(p[0])

      "#{p.join("::")}::#{n.name}" if absent?(n.name, n, p)
    rescue GiveUp
      nil
    end

    def core?(k) = CORE_NAMES.include?(k) && !@defined.key?(k) && Object.const_defined?(k) && Object.const_get(k).is_a?(Module)

    # 読むときに、名前 name の定数がどこにもないか。上から順に動くところなら、後で定義するものは数えない。home は `A::B` の A
    def absent?(name, n, home = nil)
      return false if Object.const_defined?(name) || CORE_NAMES.include?(name) || CORE_INNER.fetch(name, []).any? { |k| code.match?(/\b#{k}\b/n) }

      once = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).nil?
      @defined.fetch(name, []).all? { |d| once && (start(d) > start(n) || d.is_a?(Prism::ConstantWriteNode) && d.location.end_offset >= n.location.end_offset) || apart?(d, n, home) }
    end

    # d の定義する定数が、n からはたどれないところにあるか。`module Views; class Base; end; end` の Base は、Views を継承・include しない
    # `module Search` の中の `Base` からは見えない
    def apart?(d, n, home)
      full = SPACES.include?(d.class) ? path(d) : d.is_a?(Prism::ConstantWriteNode) ? scope(d) + [d.name] : (return false)
      at = full[0..-2]
      return at != home && home != [:Object] && (at.empty? || !handed?(at)) && !lent?(home) if home
      # `::Base`
      return !at.empty? && !handed?(at) if n.is_a?(Prism::ConstantPathNode)

      # `module M` の中の `class ::K` の本体からは、M の定数も見える
      return false if rooted_inside?(n)

      from = scope(n)
      !at.empty? && from[0, at.size] != at && !handed?(at)
    rescue GiveUp
      false
    end

    def rooted_inside?(n)
      up = enclosing(n, *SPACES)
      up && (up.constant_path.is_a?(Prism::ConstantPathNode) || rooted_inside?(up))
    end

    # モジュール・クラス at を、継承・include・別名・引数などで、ほかの名前や並びから使いうるか
    def handed?(at)
      @handed ||= @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode).each_with_object(Set[]) do |n, names|
        up = @parent[n]
        next if up.is_a?(Prism::ConstantPathNode) || SPACES.include?(up.class) && up.constant_path.equal?(n)
        next if up.is_a?(Prism::DefNode) && up.receiver.equal?(n) || up.is_a?(Prism::SingletonClassNode)
        next if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !SELVES.include?(up.name)

        n.is_a?(Prism::SelfNode) ? names.merge(scope(n)) : names << n.name
      end
      @handed.include?(at.last)
    end

    # 受け手そのものを返したり渡したりする呼び出し
    SELVES = %i[itself tap then yield_self freeze dup clone send __send__ public_send].freeze

    # home の並びに、名前のわからないものが入りうるか。トップレベルの定数は、Object に include すれば home からも見える
    def lent?(home) = home.size == 1 && core?(home[0])

    # 定数を探し始めるところ。`class C < K` の K は、C の外
    def space(n)
      c = enclosing(n, Prism::SingletonClassNode, *SPACES)
      c && !c.body.equal?(top_in(n, c)) ? space(c) : c
    end

    def top_in(n, c)
      n = @parent[n] until @parent[n].equal?(c)
      n
    end

    def scope(n)
      c = space(n)
      c = space(c) while c.is_a?(Prism::SingletonClassNode)
      c ? path(c) : []
    end

    def scope_prefix(n)
      c = space(n) or return ""
      return "#{path(c).join("::")}::" unless c.is_a?(Prism::SingletonClassNode)
      raise GiveUp unless c.expression.is_a?(Prism::SelfNode) && SPACES.include?((up = space(c)).class)

      "#<Class:#{path(up).join("::")}>::"
    end
  end
end
