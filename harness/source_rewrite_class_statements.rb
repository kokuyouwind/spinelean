# frozen_string_literal: true

require_relative "source_rewrite_dynamic_defs"

module SourceRewrite
  # 式・繰り返し・メソッドの中に書いた class・module のうち、本体に def と定数のほかの文があるもの（docs/decisions/2026-12-25-class-statements.md）。
  # クラスを作る文と、本体で動く文に分ける。クラスを作る文は、後の DynamicDefPass が読む。
  #
  #   while c; class C; f; break; end; end      while c; (class C; end; f; break); end
  #   x = (class C; @@n = 1; @@n; end)          x = (class C; def self.__sr_1; @@n = 1; @@n; end; end; C.__sr_1())
  #   x = (class << C; true; end)               x = (C; true)
  #
  # 本体の文は、クラスの中でも外でも同じに動くときは外に並べ、self・`@x`・`@@x` を使うときはクラスのメソッドにする。
  class ClassStatementPass < DynamicDefPass
    # クラスの本体の外では、別の値になるもの
    OWN = [Prism::SelfNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::YieldNode, Prism::ReturnNode, Prism::RetryNode, Prism::DefinedNode, Prism::AliasMethodNode,
           Prism::UndefNode].freeze
    LEAVING = [Prism::BreakNode, Prism::NextNode, Prism::RedoNode].freeze
    LOOPS = [Prism::WhileNode, Prism::UntilNode, Prism::ForNode, *BLOCKS].freeze
    # レシーバなしで呼ぶと、書いた場所によって答えが違うもの
    PLACED = %i[block_given? binding __method__ __callee__ local_variables eval caller caller_locations autoload autoload? require_relative].freeze

    private

    def plan
      nested = @nodes.select { |n| (SPACES.include?(n.class) || n.is_a?(Prism::SingletonClassNode)) && !still?(n) }
      nested = nested.reject { |n| within?(n, nested) }
      return if nested.empty? || hooks? || code.match?(HIDDEN)

      nested.each do |c|
        kept = @edits.dup
        t = split(c)
        @edits[c] = -> { t } if t
      rescue GiveUp
        @edits = kept
      end
    end

    # ほかの class の本体の文か（外側の class と一緒に書き換える）
    def within?(n, list) = (up = @parent[@parent[n]]) && list.any? { _1.equal?(up) }

    def split(c)
      stmts = body(c)
      single = c.is_a?(Prism::SingletonClassNode)
      return if stmts.empty? || stmts.all? { |s| s.is_a?(Prism::DefNode) || constant?(s) && !single }
      raise GiveUp if heredocs_in?(c)
      return "(#{singleton(c)})" if single
      raise GiveUp unless path(c).size == 1 && !CORE_NAMES.include?(c.name)

      return "(#{outside(c)})" if c.locals.empty? && movable_out?(c)
      raise GiveUp if stmts.any? { SPACES.include?(_1.class) }
      "(#{inside(c)})"
    end

    # `class << C; e; end`。C は、このファイルのクラスか、組み込みのクラス
    def singleton(c)
      raise GiveUp unless c.expression.is_a?(Prism::ConstantReadNode) && c.locals.empty? && body(c).all? { |s| same_outside?(s, c, []) }

      [c.expression.slice, *body(c).map { line(_1) }].join("; ")
    end

    # c の本体の文を、中に書いたクラスの本体もたどって、動く順に並べたもの
    def flatten(c) = body(c).flat_map { |s| SPACES.include?(s.class) ? flatten(s) : [s] }

    def spaces(c) = [c, *body(c).select { SPACES.include?(_1.class) }.flat_map { spaces(_1) }]

    # 本体の文を全部、クラスの外に並べてよいか
    def movable_out?(c)
      all = spaces(c)
      inner = all.drop(1)
      stmts = flatten(c)
      defs_first = stmts.drop_while { _1.is_a?(Prism::DefNode) }.none?(Prism::DefNode)
      # 中のクラスの名前は、読むところがないとき（まだ作っていない間に読めば NameError になる）
      return false if inner.any? && (!defs_first || inner.any? { |x| x.locals.any? || @nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == own_name(x) && !n.equal?(x.constant_path) } })

      stmts.all? { |s| s.is_a?(Prism::DefNode) || same_outside?(s, c, all.map { own_name(_1) }) }
    end

    def outside(c)
      stmts = flatten(c)
      lead = stmts.take_while { _1.is_a?(Prism::DefNode) }
      out = [skeleton(c, lead)]
      stmts.drop(lead.size).chunk_while { |a, b| a.is_a?(Prism::DefNode) && b.is_a?(Prism::DefNode) }.each do |run|
        out << (run[0].is_a?(Prism::DefNode) ? "#{word(c)} #{c.name}; #{run.map { line(_1) }.join("; ")}; end" : line(run[0]))
      end
      last = body(c).last
      last = body(last).last while SPACES.include?(last.class)
      out << "nil" if last.nil? && value_used?(c)
      out.join("; ")
    end

    # c と中のクラスを作り、はじめに動く def だけを置く
    def skeleton(c, defs)
      inner = body(c).filter_map { |s| SPACES.include?(s.class) ? skeleton(s, defs) : (line(s) if defs.any? { _1.equal?(s) }) }
      [head(c), *inner, "end"].join("; ")
    end

    # 本体の文を、クラスのメソッドにして呼ぶ
    def inside(c)
      stmts = body(c)
      lead = stmts.take_while { _1.is_a?(Prism::DefNode) }
      rest = stmts.drop(lead.size)
      raise GiveUp unless rest.none?(Prism::DefNode) && rest.all? { |s| same_inside?(s, c) }

      m = "#{temp}_body"
      [head(c), *lead.map { line(_1) }, "def self.#{m}", *rest.map { line(_1) }, "end", "end", "#{c.name}.#{m}()"].join("; ")
    end

    def word(c) = c.is_a?(Prism::ClassNode) ? "class" : "module"

    def head(c)
      up = c.superclass if c.is_a?(Prism::ClassNode)
      raise GiveUp unless up.nil? || up.is_a?(Prism::ConstantReadNode)

      # いつも動く前の定義が同じ上のクラスを書いていれば、もう1度書かなくてよい
      before = @nodes.find { |n| n.is_a?(Prism::ClassNode) && still?(n) && start(n) < start(c) && path(n) == path(c) && n.superclass&.slice == up&.slice } if up
      "#{word(c)} #{c.constant_path.slice}#{" < #{up.slice}" if up && !before}"
    end

    def line(s) = one_line(inner(s)).strip.force_encoding(@enc)

    # クラス c の本体の文 s が、クラスの外でも同じに動くか。names は、c と中のクラスの名前
    def same_outside?(s, c, names)
      nodes = descendants(s)
      return false if nodes.any? { |n| OWN.include?(n.class) || SPACES.include?(n.class) || n.is_a?(Prism::SingletonClassNode) || n.is_a?(Prism::DefNode) || n.class.name.match?(/InstanceVariable|ClassVariable|Constant\w*(?:Write|Target)/) }
      return false if nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && (names.include?(n.name) || scoped?(n.name, c)) }
      # ブロックの変数が、外の同じ名前の変数と1つになる
      return false if (nodes.flat_map { |n| BLOCKS.include?(n.class) ? n.locals : [] } & outer_locals(c)).any?

      nodes.all? { |n| !n.is_a?(Prism::CallNode) || n.receiver || same_function?(n) }
    end

    # 定数 name が、クラス c の中と外で違うものを指しうるか
    def scoped?(name, c)
      return true if @nodes.any? { |n| (n.is_a?(Prism::ConstantWriteNode) || SPACES.include?(n.class)) && n.name == name && enclosing(n, *SPACES) }

      up = c.superclass if c.is_a?(Prism::ClassNode)
      up && CORE_NAMES.include?(up.name) && Object.const_get(up.name).const_defined?(name, false)
    end

    def outer_locals(c)
      out = []
      while (c = @parent[c])
        out.concat(c.locals) if c.respond_to?(:locals)
        break if [Prism::DefNode, *SPACES].any? { c.is_a?(_1) }
      end
      out
    end

    # レシーバのない呼び出しが、self がクラスでも外でも同じに動くか
    def same_function?(n)
      return false if PLACED.include?(n.name)

      defs = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == n.name }
      if defs.any?
        return defs.all? { |d| @parent[@parent[d]].is_a?(Prism::ProgramNode) && d.receiver.nil? && descendants(d).none? { |x| OWN.first(3).include?(x.class) || x.class.name.include?("InstanceVariable") || x.is_a?(Prism::CallNode) && x.receiver.nil? } }
      end

      Kernel.private_method_defined?(n.name, false) && Class.instance_method(n.name).owner == Kernel
    end

    # クラス c の本体の文 s が、c のメソッドの中でも同じに動くか
    def same_inside?(s, c)
      descendants(s).none? do |n|
        case n
        when Prism::DefNode, *SPACES, Prism::SingletonClassNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::YieldNode, Prism::ReturnNode, Prism::AliasMethodNode, Prism::UndefNode then true
        when *LEAVING then leaves?(n, c)
        when Prism::CallNode then n.receiver.nil? && (PLACED.include?(n.name) || !known_function?(n, c))
        else n.class.name.match?(/Constant\w*(?:Write|Target)/)
        end
      end
    end

    def known_function?(n, c)
      return true if @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == n.name && (d.receiver.is_a?(Prism::SelfNode) || enclosing(d, *SPACES).nil?) }

      %i[new name].include?(n.name) || Kernel.private_method_defined?(n.name, false) && Class.instance_method(n.name).owner == Kernel
    end

    # break・next が、クラス c の外の繰り返しやブロックを抜けるか
    def leaves?(n, c)
      loop = enclosing(n, *LOOPS)
      loop.nil? || start(loop) < start(c)
    end
  end

  # 前の定義と、クラスとモジュールの別や上のクラスが違う `class C`。TypeError になる（docs/decisions/2026-12-25-class-statements.md）。
  #
  #   class C; end; begin; class C < A; end; rescue TypeError; 1; end      class C; end; begin; raise(TypeError, "superclass mismatch for class C"); rescue TypeError; 1; end
  class MismatchPass < DynamicDefPass
    private

    def plan
      return if hooks? || code.match?(/\b(?:cause|full_message|backtrace|remove_const|const_set)\b|\$!|\$ERROR_INFO/n)

      @nodes.select { |n| SPACES.include?(n.class) && !still?(n) }.each do |c|
        t = different(c) or next
        r = c
        r = @parent[r] until r.nil? || r.is_a?(Prism::RescueModifierNode) || r.is_a?(Prism::DefNode) || r.is_a?(Prism::BeginNode) && r.rescue_clause
        caught = r.is_a?(Prism::RescueModifierNode) ? inside?(c, r.expression) : r.is_a?(Prism::BeginNode) && inside?(c, r.statements) && catches?(r.rescue_clause)
        @edits[c] = -> { "raise(TypeError, \"#{t}\")" } if caught
      end
    end

    # c が TypeError になるときの message。はじめの定義がトップレベルに書いてあるときだけ
    def different(c)
      name = c.constant_path
      all = @nodes.select { |n| SPACES.include?(n.class) && n.constant_path.slice == name.slice || n.is_a?(Prism::ConstantWriteNode) && n.name.to_s == name.slice }
      first = all[0]
      return unless name.is_a?(Prism::ConstantReadNode) && enclosing(c, *SPACES).nil? && !CORE_NAMES.include?(name.name) && first && !first.equal?(c) && SPACES.include?(first.class) && @parent[@parent[first]].is_a?(Prism::ProgramNode)
      return "#{name.slice} is not a #{c.is_a?(Prism::ClassNode) ? "class" : "module"}" if first.class != c.class
      return unless c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode)

      # 上のクラスの名前が違い、どちらも class で書いたもの
      up = first.superclass
      other = @nodes.any? { |n| n.is_a?(Prism::ClassNode) && n.constant_path.slice == c.superclass.slice }
      "superclass mismatch for class #{name.slice}" if other && (up.nil? || up.is_a?(Prism::ConstantReadNode) && up.name != c.superclass.name && @nodes.none? { |n| n.is_a?(Prism::ConstantWriteNode) && [up.name, c.superclass.name].include?(n.name) })
    end
  end
end
