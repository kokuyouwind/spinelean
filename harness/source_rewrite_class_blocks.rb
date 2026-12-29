# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_params"

# クラスとモジュールの関数の `&b` のうち、同じ名前のインスタンスメソッドがあるもの（docs/decisions/2026-12-24-keyword-box.md）
module SourceRewrite
  # ExplicitBlockPass は、f という名前の def と呼び出しが全部書き換えられるときだけ `def self.f(&b)` を書き換える。残ったものは、
  # クラスの関数だけを別の名前 `__sr_class_f` に変え、受け手がクラスだと文面からわかる呼び出し（`C.f`・`self.class.f`・クラスの関数の中の
  # `f`）だけを、その名前を呼ぶ形にする。元の名前には、呼ばれたら意味論の対象外で止まる関数を残すので、書き換えなかった呼び出しが
  # 違う結果になることはない。
  class ClassBlockPass < ExplicitBlockPass
    private

    def plan
      return unless @nodes.grep(Prism::DefNode).any? { |n| n.receiver.is_a?(Prism::SelfNode) && n.parameters&.block }
      return if helpers_redefined? || code.match?(/\b(?:parameters|arity|ruby2_keywords|curry|singleton_methods|methods|respond_to\?|__method__|caller|caller_locations|backtrace|refine)(?!\w)|\.args\b/n)

      @owners = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }.group_by(&:name)
      functions = @nodes.grep(Prism::DefNode).select { |n| n.receiver.is_a?(Prism::SelfNode) && n.name != :new }.group_by(&:name)
      functions.each { |name, ds| rename(name, ds) if ds.any? { |d| d.parameters&.block } && ds.all? { |d| renamable?(d) } }
      prepend_definitions { BLOCK_VALUE } if @checked
    end

    def rename(name, ds)
      # 必須の引数の数が揃っていれば Proc をその後ろに、違えば先頭に置く
      sizes = ds.map { |d| required(d) }.uniq
      front = sizes.size == 1 ? sizes[0] : 0
      @at = ds.to_h { |d| [enclosing(d, Prism::ClassNode, Prism::ModuleNode).name, d] }
      ds.each do |d|
        yields(d).each { |n| @edits[n] = n.is_a?(Prism::YieldNode) ? -> { yield_text(n, UNUSED) } : -> { "(!#{UNUSED}.nil?)" } } unless d.parameters&.block
        @edits[d] = -> { "#{renamed_def(d, front)}; def self.#{name}(*#{PREFIX}args); #{plain_call(d, front)}; end" }
      end
      @nodes.grep(Prism::CallNode).each do |c|
        next unless c.is_a?(Prism::CallNode) && c.name == name && (d = target(c))
        # 引数の数が合わない呼び出しなど、書き換えられないものは、動いたら対象外で止める
        next plain_target?(c, ds) || @edits[c] = -> { STOP } unless passable?(c, c.receiver.is_a?(Prism::ConstantReadNode) ? [d] : ds, front)

        @checked ||= unknown_block?(c) && !made_block?(c)
        @edits[c] = -> { "#{text(c.receiver) + c.call_operator_loc.slice.b if c.receiver}#{new_name(name)}#{call_text(c, front).delete_prefix(head_text(c, c.receiver))}" }
      end
    end

    # 引数がいくつでもよい def に、元の名前の関数から渡す引数の数の上限
    MOST = 4

    # 元の名前の関数の本体。ブロックなしで呼ばれたら、引数の数を確かめてから、Proc の代わりに nil を渡して呼ぶ
    def plain_call(d, front)
      p = d.parameters
      return STOP if !plain_parameters?(d) || renamed?(d.name)

      least = required(d)
      most = p&.rest ? least + MOST : least + (p ? p.optionals.size : 0)
      xs = "#{PREFIX}args"
      wrong = p&.rest ? STOP : "raise(ArgumentError, \"wrong number of arguments (given \#{#{xs}.size}, expected #{least == most ? least : "#{least}..#{most}"})\")"
      wrong = "#{xs}.size < #{least} ? raise(ArgumentError, \"wrong number of arguments (given \#{#{xs}.size}, expected #{least}+)\") : #{STOP}" if p&.rest && least.positive?
      calls = (least..most).map { |n| "#{xs}.size == #{n} ? #{new_name(d.name)}(#{Array.new(n) { "#{xs}[#{_1}]" }.insert(front, "nil").join(", ")}) : " }
      "block_given? ? #{STOP} : #{calls.join}#{wrong}"
    end

    # 別名か `super_method` から呼ばれると、下のクラスで定義し直した関数ではなく、この関数に着く
    def renamed?(name)
      code.match?(/\bsuper_method\b/n) || @nodes.of(Prism::AliasMethodNode, Prism::CallNode).any? do |n|
        old = n.is_a?(Prism::AliasMethodNode) ? n.old_name : (n.arguments&.arguments&.at(1) if n.is_a?(Prism::CallNode) && n.name == :alias_method)
        old && !(old.is_a?(Prism::SymbolNode) && old.unescaped != name.to_s)
      end
    end

    def plain_parameters?(d) = (p = d.parameters).nil? || (p.keywords.empty? && p.keyword_rest.nil?)

    # 書き換えずに、元の名前の関数に渡してよい呼び出しか
    def plain_target?(c, ds)
      pos, kh = call_args(c)
      c.block.nil? && kh.nil? && pos.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) } && ds.all? { |d| plain_parameters?(d) }
    end

    # `&b` のない def が、受け取った Proc を入れる変数
    UNUSED = "#{PREFIX}blk"
    STOP = "#{PREFIX}out_of_model(\"a class function whose block is not passed as written\")"

    def required(d) = d.parameters ? d.parameters.requireds.size : 0

    def yields(d) = descendants(d).select { |x| (x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && x.name == :block_given?)) && enclosing(x, Prism::DefNode).equal?(d) }

    # c の引数の数が ds のどれにも合い、Proc を引数の列の front 番目に入れても、評価の順が変わらないか
    def passable?(c, ds, front)
      return false if heredocs_in?(c) || c.attribute_write? || c.safe_navigation?

      pos, kh = call_args(c)
      return false if pos.first(front + 1).any?(Prism::SplatNode) || pos.any?(Prism::ForwardingArgumentsNode)
      return false unless ds.all? { |d| fits?(d.parameters, pos, kh) }

      case c.block
      when nil then true
      when Prism::BlockNode then !jumps?(c.block.body, Prism::BreakNode, Prism::RedoNode)
      else !c.block.expression.nil? && !rebinds_block?(c) && (!unknown_block?(c) || checkable?(c, pos.size > front || !kh.nil?))
      end
    end

    def fits?(p, pos, kh)
      return pos.empty? && kh.nil? if p.nil?

      n = pos.size + (hash_argument?(kh, p) ? 1 : 0)
      # `**h` だけなら、h が空のときは何も渡さない
      least = n > pos.size && kh.elements.all?(Prism::AssocSplatNode) ? pos.size : n
      least >= p.requireds.size && (!p.rest.nil? || (n <= p.requireds.size + p.optionals.size && pos.none?(Prism::SplatNode)))
    end

    def new_name(name) = "#{PREFIX}class_#{name.to_s.sub("?", "_p").sub("!", "_x")}"

    # クラスの本体に直接書いた、`&b` のほかにブロックを使わない def か
    def renamable?(d)
      k = @parent[@parent[d]]
      return false unless (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.constant_path.is_a?(Prism::ConstantReadNode) && @owners[k.name].size == 1 && d.name.match?(/\A[a-z_]\w*[?!]?\z/)
      return false if (rest = descendants(d).select { |x| bare_yield?(x, d) || x.is_a?(Prism::SuperNode) }).any? && (d.parameters&.block || !(rest - yields(d)).empty?)
      return false if yields(d).any? { |x| heredocs_in?(x) || (d.parameters && x.location.start_offset < d.parameters.location.end_offset) }

      p = d.parameters or return true
      p.requireds.all?(Prism::RequiredParameterNode) && p.posts.empty? && !p.rest.is_a?(Prism::ImplicitRestNode) && !p.keyword_rest.is_a?(Prism::ForwardingParameterNode) &&
        !p.keyword_rest.is_a?(Prism::NoKeywordsParameterNode) && (p.block.nil? || p.block.name) && !heredocs_in?(p)
    end

    # 引数の並びに Proc を足した def。`&b` のない def は、受け取った Proc を使わない
    def renamed_def(d, front)
      p = d.parameters
      mark = "def self.#{new_name(d.name)}"
      return "#{mark}(#{UNUSED})".b + render((d.rparen_loc || d.name_loc).end_offset, d.location.end_offset, [d.body].compact) if p.nil?

      required = p.requireds.map { text(_1) }.insert(front, (p.block&.name || UNUSED).to_s)
      list = [*required, *[*p.optionals, p.rest, *p.keywords, p.keyword_rest].compact.map { text(_1) }]
      mark.b + rebuilt_def(d, list, []).byteslice((d.name_loc.end_offset - d.location.start_offset)..)
    end

    # c が必ず届く、名前を変えたクラスの関数（受け手がクラスの中の self なら、その下のクラスの同じ名前の関数でもよい）
    def target(c)
      d = enclosing(c, Prism::DefNode)
      k = enclosing(c, Prism::ClassNode, Prism::ModuleNode)
      start = case r = c.receiver
              when Prism::ConstantReadNode then r.name
              when nil, Prism::SelfNode
                return if (d && !d.receiver.is_a?(Prism::SelfNode)) || (moved_self? && enclosing(c, Prism::BlockNode, Prism::DefNode).is_a?(Prism::BlockNode))

                k&.name
              when Prism::CallNode
                return unless r.name == :class && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode)) && d && d.receiver.nil? && k.is_a?(Prism::ClassNode)
                return if moved_self? && enclosing(c, Prism::BlockNode, Prism::DefNode).is_a?(Prism::BlockNode)

                k.name
              end
      found = start && definition(start)
      found if found && defined_before?(found.location.start_offset, c, d)
    end

    # ブロックの中の self が変わりうるファイルか
    def moved_self? = (@moved_self ||= code.match?(/\b\w+_(?:eval|exec)\b|\bdefine_(?:singleton_)?method\b/n) ? :yes : :no) == :yes

    # クラス name か、その上のクラスにある def
    def definition(name)
      seen = []
      until name.nil? || seen.include?(name) || @owners[name]&.size != 1
        return @at[name] if @at[name]

        seen << name
        up = @owners[name][0]
        name = up.is_a?(Prism::ClassNode) && up.superclass.is_a?(Prism::ConstantReadNode) ? up.superclass.name : nil
      end
    end

    # 呼び出しが動くときに、def はもう済んでいるか
    def defined_before?(at, call, inside)
      return true if at < call.location.start_offset
      return false if inside.nil?

      @root.statements.body.take_while { |s| s.location.start_offset < at }.all? { |s| defines_only?(s) }
    end
  end
end
