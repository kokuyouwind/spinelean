# frozen_string_literal: true

require_relative "source_rewrite_class_variables"

module SourceRewrite
  # 2度目の代入や `A += 2` で値の変わる定数を、グローバル変数にする（docs/decisions/2026-12-29-short-forms.md）。
  # 意味論の定数は、1度だけ値を入れるもの。
  #
  #   A = 1; A += 2; p A                          $__sr_1_A = 1; $__sr_1_A += 2; p $__sr_1_A
  #   module M; X = 0; end; M::X ||= 5            module M; $__sr_1_X = 0; end; $__sr_1_X ||= 5
  #
  # はじめの代入が、ほかのどの使うところよりも文面で前にあり、必ず動くところに書いてあって、どの定数を指すかが文面で決まるときだけ。
  class ChangedConstantPass < ClassVariablePass
    COMPOUND = [Prism::ConstantOperatorWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode].freeze
    BARE_WRITES = [Prism::ConstantWriteNode, Prism::ConstantTargetNode, *COMPOUND].freeze
    PATH_WRITES = [Prism::ConstantPathWriteNode, Prism::ConstantPathOperatorWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode].freeze
    PATHS = [Prism::ConstantPathNode, Prism::ConstantPathTargetNode].freeze
    # 定数を、名前の値や一覧で読むものと、2度目の代入の警告を見せうるもの
    SEEN = /\b(?:const_\w+|constants|remove_const|private_constant|deprecate_constant|binding|eval|class_eval|module_eval|instance_eval|class_exec|module_exec|instance_exec|global_variables|autoload|Ractor)\b|\bdefined\?|\$stderr\b|\bSTDERR\b/n
    # 定数に入れると、その名前のつくものを作る呼び出し
    MAKERS = /\b(?:(?:Class|Module|Struct)\s*\.\s*new|Data\s*\.\s*define)\b/n

    def self.better?(source)
      source.b.scan(/(?<![\w.$@])[A-Z]\w*(?=\s*=(?![=~>]))/n).tally.any? { |_, k| k > 1 } && new(source, Prism.parse(source).value, Counter.new(0, {}, source, nil)).changes?
    end

    def changes?
      plan
      @edits.any?
    rescue GiveUp
      false
    end

    private

    def plan
      writes = @nodes.select { |n| BARE_WRITES.include?(n.class) || n.is_a?(Prism::ConstantPathTargetNode) } + PATH_WRITES.flat_map { @nodes.grep(_1) }.map(&:target)
      names = writes.group_by(&:name).select { |k, ws| k && (ws.size > 1 || COMPOUND.include?(ws[0].class)) }.keys
      return if names.empty? || code.match?(SEEN)

      names.each do |name|
        kept = @edits.dup
        homes(name).each { |home, us| replace(home, us) }
      rescue GiveUp
        @edits = kept
      end
    end

    # 定数の持ち主の path ごとの、使うところ
    def homes(name)
      raise GiveUp unless name.to_s.ascii_only? && @nodes.none? { |n| SPACES.include?(n.class) && n.constant_path.name == name }

      us = @nodes.select { |n| (n.is_a?(Prism::ConstantReadNode) || BARE_WRITES.include?(n.class) || PATHS.include?(n.class)) && n.name == name }
      made = us.select { |n| BARE_WRITES.include?(n.class) }.group_by { |n| scopes(n).first || [] }
      groups = us.group_by { |n| BARE_WRITES.include?(n.class) ? scopes(n).first || [] : found(n, made.keys) }
      # 内側の定数がまだないうちは、外側の同じ名前の定数が見つかる
      raise GiveUp if groups.size > 1 && groups.any? { |_, g| !g.min_by { start(_1) }.is_a?(Prism::ConstantWriteNode) }

      groups
    end

    # n を囲むクラスとモジュールの path。内側から
    def scopes(n)
      out = []
      child = n
      while (up = @parent[child])
        raise GiveUp if up.is_a?(Prism::SingletonClassNode)

        out << path(up) if SPACES.include?(up.class) && up.body.equal?(child)
        child = up
      end
      out
    end

    def found(n, made)
      if PATHS.include?(n.class)
        home = n.parent ? resolve(n.parent) : []
        raise GiveUp if n.parent && inherited?(n.parent, home)

        return made.include?(home) ? home : raise(GiveUp)
      end
      in_scopes = scopes(n)
      home = in_scopes.find { made.include?(_1) } and return home
      # 継承と include で届く定数は、トップレベルの定数より先に見つかる
      raise GiveUp if !made.include?([]) || in_scopes.any? && ancestors(in_scopes.first).any? { made.include?(_1) }

      []
    end

    # 外側のクラスでは見つからず、トップレベルの前に、継承や include で届くところで見つかるか
    def inherited?(k, home)
      names = k.slice.split("::").map(&:to_sym)
      return false if names[0] == :"" || home != names || lexical(k).empty?

      ancestors(lexical(k).first).any? { |a| @nodes.any? { |c| SPACES.include?(c.class) && path(c) == a + [names[0]] } }
    end

    def replace(home, us)
      us = us.sort_by { start(_1) }
      changed = us.select { |n| !n.is_a?(Prism::ConstantReadNode) && !n.is_a?(Prism::ConstantPathNode) || PATH_WRITES.include?(@parent[n].class) }
      return if changed.size < 2

      w = us.first
      body = @parent[w]
      raise GiveUp unless w.is_a?(Prism::ConstantWriteNode) && body.is_a?(Prism::StatementsNode) && (home.empty? ? @parent[body].is_a?(Prism::ProgramNode) : always?(@parent[body]))
      raise GiveUp if descendants(w.value).any? { |x| us.any? { _1.equal?(x) } } || home.any? && frozen?(home)

      g = "$#{temp}_#{w.name}"
      us.each { |n| use(n, g) }
    end

    def frozen?(home) = @nodes.grep(Prism::CallNode).any? { |c| c.name == :freeze && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || c.receiver.respond_to?(:name) && home.include?(c.receiver.name)) }

    def use(n, g)
      up = @parent[n]
      # クラスとして使う形と、値の代わりに書けない形
      raise GiveUp if SPACES.include?(up.class) || PATHS.include?(up.class) || up.is_a?(Prism::ImplicitNode) || up.class.name.match?(/Pattern|InNode|Match|Rescue/)

      write = PATH_WRITES.include?(up.class) ? up : n
      if write.respond_to?(:value)
        raise GiveUp if code.match?(MAKERS) && !constant?(write.value)

        @edits[write] = -> { written(write, n, g) }
      else
        @edits[n] = -> { g }
      end
    end

    def written(write, target, g)
      head = write.equal?(target) ? start(write) + write.name.to_s.bytesize : target.location.end_offset
      op = { "OrWriteNode" => "||", "AndWriteNode" => "&&" }.find { |k, _| write.class.name.end_with?(k) }&.last
      # クラスの本体の文に書いた `$x ||= v` は、そのままでは読めない
      return "#{g} = (#{g} #{op} (#{text(write.value)}))" if op && SPACES.include?(@parent[@parent[write]].class)

      g.b + render(head, write.location.end_offset, [write.value])
    end
  end
end
