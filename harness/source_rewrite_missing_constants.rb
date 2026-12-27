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
    # 組み込みのクラスの中にある定数。このファイルのクラスが継承・include で見ることがある
    CORE_INNER = CORE_NAMES.filter_map { |k| Object.const_get(k) if Object.const_defined?(k) }.grep(Module).reject { _1 == Object }.flat_map(&:constants).to_set.freeze
    LOADS = /\b(?:require|require_relative|load|autoload)\b/n

    private

    def plan
      return if code.match?(REFUSED) || own_raise? || code.match?(LOADS) || error_parts_read?(added: false) || twisted?

      # `M__sr_v` は、前の段が書いた、モジュール M の値（source_rewrite_module_values.rb）
      reads = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| read?(n) && !n.name.end_with?("#{PREFIX}v") }
      @dead = {}.compare_by_identity
      loop do
        @defined = definitions
        gone = reads.filter_map { |n| (c = @parent[n]).is_a?(Prism::ClassNode) && c.superclass.equal?(n) && !dead?(n) && !heredocs_in?(c) && (m = lacking(n)) && [c, m] }
        break if gone.empty?

        gone.each { |c, m| @dead[c] = m }
      end
      @dead.each { |c, m| @edits[c] = -> { error(m) } unless dead?(@parent[c]) }
      reads.each do |n|
        next if dead?(n) || later?(n) || mixed_in?(n) || (m = lacking(n)).nil?

        @edits[whole(n)] = -> { error(m) }
        @counter.undefined&.push([n.location.start_line, n.name.to_s, "NameError"])
      end
    end

    # 後ろで定義する名前の、トップレベルでの読み出し。意味論が、読んだときに NameError を起こす
    def later?(n) = n.is_a?(Prism::ConstantReadNode) && whole(n).equal?(n) && @defined.fetch(n.name, []).any? { |d| d.is_a?(Prism::ConstantWriteNode) ? start(d) > start(n) : SPACES.include?(d.class) } && scope(n).empty?

    # `include Nope`。クラスの本体の途中で止まる形は、書いたままのほうが直し方を案内できる
    def mixed_in?(n) = (c = @parent[@parent[n]]).is_a?(Prism::CallNode) && %i[include extend prepend].include?(c.name) && !c.receiver.equal?(n)

    # `Nope.f(1) { … }.g` の全体。受け手で例外になるので、呼び出しは動かない。引数の中で代入する変数は、後で読まれうるので残す
    def whole(n)
      up = @parent[n]
      return n unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !heredocs_in?(up) && descendants(up).none? { |x| x.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) }

      whole(up)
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
      return (absent?(n.name, n) ? n.name.to_s : nil) if n.parent.slice == "Object"

      p = resolve(n.parent, scope(n))
      return unless @defined[p.last]&.any? { |d| SPACES.include?(d.class) && path(d) == p } || p.size == 1 && core?(p[0])

      "#{p.join("::")}::#{n.name}" if absent?(n.name, n)
    rescue GiveUp
      nil
    end

    def core?(k) = CORE_NAMES.include?(k) && !@defined.key?(k) && Object.const_defined?(k) && Object.const_get(k).is_a?(Module)

    # 読むときに、名前 name の定数がどこにもないか。上から順に動くところなら、後で定義するものは数えない
    def absent?(name, n)
      return false if Object.const_defined?(name) || CORE_NAMES.include?(name) || CORE_INNER.include?(name)

      once = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).nil?
      @defined.fetch(name, []).all? { |d| once && (start(d) > start(n) || d.is_a?(Prism::ConstantWriteNode) && d.location.end_offset >= n.location.end_offset) }
    end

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
