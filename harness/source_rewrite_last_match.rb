# frozen_string_literal: true

require_relative "regexp_values"
require_relative "source_rewrite_splat"

module SourceRewrite
  # `$~`（と `$1` など）を読むメソッドの中の、`$~` を書く組み込みのメソッドを、`match` を先に呼ぶ形にする
  # （docs/decisions/2026-12-24-last-match.md）。harness/ast.rb は、`$~` を書くものとして `=~`・`match`・`sub`・`gsub`・`scan` などだけを読む。
  #
  #   s[/b(.)/]             (s.match(/b(.)/); __sr_lm_index(s, /b(.)/))
  #   s.slice(x)            (__sr_lm_sets(s, x) && s.match(x); __sr_lm_slice(s, x))
  #   case s; when /a(.)/   if (… s.match(/a(.)/) …)
  #   s.gsub(re).with_index { |m, i| … }   (n = -1; s.gsub(re) { |m| i = (n += 1); … })
  #
  # `__sr_lm_index` などは、もとのメソッドを呼ぶだけの関数。`$~` はメソッドの呼び出しごとの値なので、関数の中で書いた `$~` は見えない
  class LastMatchPass < CasePass
    include Prelude

    LM = "#{PREFIX}lm_"
    # 前から探すもの（1つ目の引数で `match` したものが `$~` に残る）と、後ろから探すもの
    FORWARD = %i[[] slice partition index].freeze
    BACKWARD = %i[rpartition].freeze
    BYTES = { byteindex: "match", byterindex: "rindex" }.freeze
    NAMES = { :[] => "index", :index => "index_of", :start_with? => "start", :slice! => "cut", :[]= => "set", :=== => "eqq", :sub! => "sub_bang", :gsub! => "gsub_bang" }.freeze
    WRITERS = %i[[] []= slice slice! partition rpartition byteindex byterindex index rindex start_with? === match split sub gsub sub! gsub! scan =~].freeze
    # ブロックを呼ぶ前に `$~` を書くもの
    BLOCK_SETTERS = %i[sub gsub sub! gsub! scan].freeze
    # `$~` に nil を入れる式
    NONE = '"".match(/(?!)/)'

    BOUNDARY = 'n = 0; k = 0; x.each_char { |c| n < i && (n += c.bytesize; k += 1) }; n == i ? k : raise(IndexError, "offset #{i} does not land on character boundary");'

    MARK = ":#{LM}definitions"

    # ブロックのない `s.sub("a", "b")`・`s.scan(x)` で、パターンが正規表現のリテラルでないもの
    def self.string_pattern?(n)
      as = n.arguments&.arguments || []
      n.block.nil? && !n.safe_navigation? && !as.empty? && !RegexpValues.regexp?(as[0]) && (n.name == :scan ? as.size == 1 : %i[sub gsub sub! gsub!].include?(n.name) && as.size == 2) &&
        as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
    end

    def run
      out = super
      out.include?(MARK) ? out.sub("#{MARK};") { definitions } : out
    end

    private

    def plan
      return unless code.match?(/\$[~&`'+1-9]|\$LAST_MATCH_INFO/n)
      # `\K` は当たった位置を後ろにずらすので、先頭で当たったかを `begin(0)` で決められない
      @keeps = code.include?('\K')

      @scopes = [@root, *@nodes.grep(Prism::DefNode)].filter_map do |s|
        inside = inside(s)
        reads = inside.select { |n| read?(n) }
        [s, inside, reads] if reads.any?
      end
      return if @scopes.empty? || helpers_redefined? || writers_redefined?

      @values = RegexpValues.new(@root)
      return if own_writer_called?

      @asked = {}
      @scopes.each do |s, inside, reads|
        inside.each do |n|
          next if in_proc?(n, s)

          case n
          when Prism::CaseNode then case_node(n)
          when Prism::CallNode then call(n, s, reads)
          end
        end
      end
      # 要る関数は、文面を作るとわかる
      prepend_definitions { "#{MARK};" } if @edits.any?
    end

    # s の中のノード。中のメソッド・クラスの定義の中を除く
    def inside(s)
      out = []
      stack = s.is_a?(Prism::DefNode) ? [s.body].compact : [s]
      while (n = stack.pop)
        out << n
        n.compact_child_nodes.reverse_each { |c| stack << c unless c.is_a?(Prism::DefNode) || c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::SingletonClassNode) }
      end
      out
    end

    def read?(n) = n.is_a?(Prism::NumberedReferenceReadNode) || n.is_a?(Prism::BackReferenceReadNode) || (n.is_a?(Prism::GlobalVariableReadNode) && %i[$~ $LAST_MATCH_INFO].include?(n.name))

    # harness/ast.rb は、Proc の中の `$~` を読まない
    def in_proc?(n, scope)
      until n.nil? || n.equal?(scope)
        return true if n.is_a?(Prism::LambdaNode)

        up = @parent[n]
        return true if n.is_a?(Prism::BlockNode) && up.is_a?(Prism::CallNode) && ((up.receiver.nil? && %i[proc lambda].include?(up.name)) || up.name == :new)

        n = up
      end
      false
    end

    # 組み込みのクラスのこれらのメソッドを、このファイルが定義し直しているか
    def writers_redefined?
      names = WRITERS + %i[is_a? to_str match with_index then]
      @nodes.any? do |n|
        next true if n.is_a?(Prism::DefNode) && n.name == :to_str
        next false unless n.is_a?(Prism::DefNode) && names.include?(n.name)
        next true if %i[=== is_a?].include?(n.name)

        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        c.nil? ? !n.receiver.nil? : c.is_a?(Prism::ModuleNode) || CORE_NAMES.include?(c.name) || (c.superclass.respond_to?(:name) && CORE_NAMES.include?(c.superclass.name))
      end
    end

    # 自作のクラスにもある名前（`def self.byterindex` など）を、文字列と決まらないものに正規表現を渡して呼んでいるか。
    # String のメソッドか自作のメソッドかが決まらない
    def own_writer_called?
      names = WRITERS - %i[match =~] & @nodes.grep(Prism::DefNode).map(&:name)
      names.any? && @nodes.grep(Prism::CallNode).any? do |n|
        names.include?(n.name) && n.receiver && !string_literal?(n.receiver) && (n.arguments&.arguments || []).first.then { |a| a && maybe_regexp?(a) }
      end
    end

    def string_literal?(e) = e.is_a?(Prism::StringNode) || e.is_a?(Prism::InterpolatedStringNode)

    def regexp?(e) = RegexpValues.regexp?(e)

    def maybe_regexp?(e) = @values.maybe?(e)

    def call(n, scope, reads)
      return with_index(n) if n.name == :with_index
      return if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n)

      as = n.arguments&.arguments || []
      return if as.empty? || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      return match_block(n, as) if n.name == :match && n.block
      return if n.block

      case n.name
      when :===
        return if as.size != 1 || !maybe_regexp?(n.receiver)

        @edits[n] = -> { held(n, as) { |r, (v)| eqq(n.receiver, r, v) } }
      when *FORWARD
        return if read?(n.receiver) # `$~[k]`

        # 位置の引数がある index は、始める場所が違う。正規表現のリテラルなら harness/ast.rb が読む
        return if !maybe_regexp?(as[0]) || as.size > (%i[[] slice].include?(n.name) ? 2 : 1) || (n.name == :index && regexp?(as[0]))

        @edits[n] = -> { held(n, as) { |r, vs| "#{sets(as[0], r, vs[0])}#{r}.match(#{vs[0]}); #{ask(n.name, r, vs)}" } }
      when *BACKWARD
        return if !maybe_regexp?(as[0]) || as.size > 1

        @edits[n] = -> { held(n, as) { |r, vs| "#{sets(as[0], r, vs[0])}#{last_search(r, vs[0], as[0])}; #{ask(n.name, r, vs)}" } }
      when *BYTES.keys
        # 意味論の byteindex は、正規表現を受け取らない
        return if !regexp?(as[0]) || as.size > 2
        return byte_offset(n, as) if as.size == 2

        @edits[n] = -> { held(n, as) { |r, vs| "#{r}.#{BYTES[n.name]}(#{vs[0]}); $~ && $~.pre_match.bytesize" } }
      when :start_with?
        return start_with_any(n, as) if as.size > 1
        return unless maybe_regexp?(as[0])

        @edits[n] = -> { held(n, as) { |r, vs| "#{sets(as[0], r, vs[0])}#{match_at_start(r, vs[0])}; #{ask(n.name, r, vs)}" } }
      when :slice!
        return if !maybe_regexp?(as[0]) || as.size > 2 || (as[1] && !as[1].is_a?(Prism::IntegerNode))

        @edits[n] = -> { held(n, as) { |r, vs| regexp?(as[0]) ? sliced(r, vs, as[1]) : "#{ask_regexp(vs[0])} ? (#{sliced(r, vs, as[1])}) : #{ask(n.name, r, vs)}" } }
      when :[]=
        return if !regexp?(as[0]) || as.size != 2

        @edits[n] = -> { held(n, as) { |r, vs| "#{r}.match(#{vs[0]}); #{ask(n.name, r, vs)}" } }
      when :sub, :gsub, :sub!, :gsub!, :scan
        # 文字列のパターンが残す `$~` は、意味論にない。後で読まないときだけ
        return if !self.class.string_pattern?(n) || !unread_after?(n, scope, reads)

        @edits[n] = -> { held(n, as) { |r, vs| ask(n.name, r, vs) } }
      when :split
        # CRuby の split は `$~` を変え、Spinel は変えない。後で読まないときだけ
        @edits[n] = -> { held(n, as) { |r, vs| ask(n.name, r, vs) } } if maybe_regexp?(as[0]) && unread_after?(n, scope, reads)
      end
    end

    # 後ろから探して `$~` を決める。harness/ast.rb は、`rindex` に正規表現のリテラルを渡すものだけを読む
    def last_search(r, v, node) = regexp?(node) ? "#{r}.rindex(#{v})" : "#{r}.rindex(/\#{#{v}.to_s}/)"

    # `s.byteindex(re, i)`。位置を文字の数に直す。文字の途中なら IndexError、範囲の外なら nil
    def byte_offset(n, as)
      last = n.name == :byterindex
      @asked[last ? :last_offset : :offset] = true
      @edits[n] = lambda do
        held(n, as) do |r, vs|
          i = temp
          "#{i} = #{LM}#{"last_" if last}offset(#{r}, #{vs[1]}); #{i} ? #{r}.#{last ? "rindex" : "match"}(#{vs[0]}, #{i}) : !#{NONE}.nil?; $~ && $~.pre_match.bytesize"
        end
      end
    end

    # `s.slice!(re)`・`s.slice!(re, 2)`。当たらなかった組は CRuby が ""、Spinel が nil
    def sliced(r, vs, group)
      return "#{r} << \"\"; #{r}.match(#{vs[0]}) ? (#{r}[$~.begin(0), $~[0].size] = \"\"; $~[0]) : nil" unless group

      k = temp
      from, ok = group.value.negative? ? ["$~.size - #{-group.value}", "#{k} > 0"] : [vs[1], "#{k} < $~.size"]
      "#{r} << \"\"; #{r}.match(#{vs[0]}) && (#{k} = #{from}; #{ok} ? ($~[#{k}].nil? && __sr_out_of_model(\"String#slice! of a group that did not match\"); " \
        "#{r}[$~.begin(#{k}), $~[#{k}].size] = \"\"; $~[#{k}]) : nil)"
    end

    # 先頭で当たるものだけを `$~` に残す。いちばん前に当たるところを探すので、先頭で当たるなら、それが見つかる
    def match_at_start(r, v) = @keeps ? "#{r}.match(/\\A\#{#{v}.to_s}/)" : "#{r}.match(#{v}) && $~.begin(0) > 0 && #{NONE}"

    # `s.start_with?(/a/, "b")`。前から順に、当たるまで試す
    def start_with_any(n, as)
      return unless as.any? { |a| regexp_literal?(a) } && as.all? { |a| regexp_literal?(a) || a.is_a?(Prism::StringNode) }

      @asked[:text] = true
      @edits[n] = lambda do
        held(n, as) do |r, vs|
          tests = as.zip(vs).map { |a, v| regexp?(a) ? "!(#{match_at_start(r, v)}; $~).nil?" : "#{r}.start_with?(#{v})" }
          "#{LM}text(#{r}) ? (#{tests.join(" || ")}) : #{ask(:start_with?, r, vs)}"
        end
      end
    end

    # 受け手と引数を一度ずつ評価してから、block の文面を続ける
    def held(n, as)
      steps = []
      vs = [n.receiver, *as].map do |e|
        next text(e) if constant?(e) || regexp_literal?(e) || (read_only?(e) && as.all? { |a| read_only?(a) || regexp_literal?(a) })

        t = temp
        steps << "#{t} = (#{text(e)}); "
        t
      end
      "(#{steps.join}#{yield vs[0], vs.drop(1)})"
    end

    def regexp_literal?(e) = e.is_a?(Prism::RegularExpressionNode)

    # `r.match(a)` を、String か Symbol に Regexp を渡すときだけ動かす前置き
    def sets(node, r, a)
      @asked[regexp?(node) ? :text : :sets] = true
      regexp?(node) ? "#{LM}text(#{r}) && " : "#{LM}sets(#{r}, #{a}) && "
    end

    def ask(name, r, vs)
      key = [name, vs.size]
      @asked[key] = true
      "#{helper(name, vs.size)}(#{[r, *vs].join(", ")})"
    end

    def helper(name, size) = "#{LM}#{NAMES[name] || name}#{size unless size == 1}"

    # `p === v`。Regexp が String・Symbol でない値に当たらなければ、`$~` は nil
    def eqq(node, p, v)
      @asked[:text] = true
      hit = "(#{LM}text(#{v}) ? !#{p}.match(#{v}).nil? : !#{NONE}.nil?)"
      regexp?(node) ? hit : "(#{ask_regexp(p)} ? #{hit} : #{ask(:===, p, [v])})"
    end

    def ask_regexp(x)
      @asked[:regexp] = true
      "#{LM}regexp(#{x})"
    end

    def definitions
      @asked.keys.map do |k|
        case k
        when :text then "def #{LM}text(x); x.is_a?(String) || x.is_a?(Symbol); end;"
        when :regexp then "def #{LM}regexp(x); Regexp === x; end;"
        when :offset
          "def #{LM}offset(x, i); i += x.bytesize if i < 0; return nil if i < 0 || i > x.bytesize; #{BOUNDARY} end;"
        when :last_offset
          "def #{LM}last_offset(x, i); i += x.bytesize if i < 0; return nil if i < 0; i = x.bytesize if i > x.bytesize; #{BOUNDARY} end;"
        when :sets then "def #{LM}sets(x, a); Regexp === a && (x.is_a?(String) || x.is_a?(Symbol)); end;"
        else
          name, size = k
          vs = (1..size).map { |i| "a#{i unless size == 1}" }
          # 意味論は、Symbol の start_with? に正規表現を渡せない
          body = { :[] => "x[#{vs.join(", ")}]", :[]= => "x[a1] = a2", :=== => "x === a", :start_with? => "(x.is_a?(Symbol) ? x.to_s : x).start_with?(#{vs.join(", ")})" }[name] || "x.#{name}(#{vs.join(", ")})"
          "def #{helper(name, size)}(#{["x", *vs].join(", ")}); #{body}; end;"
        end
      end.join(" ")
    end

    # --- case ---

    def case_node(c)
      cs = c.conditions.flat_map(&:conditions)
      return if c.predicate.nil? || cs.none? { |e| maybe_regexp?(e.is_a?(Prism::SplatNode) ? e.expression : e) || (e.is_a?(Prism::SplatNode) && @values.flows) }
      return if heredocs_in?(c.predicate) || cs.any? { heredocs_in?(_1) } || (splat_differs? && cs.any?(Prism::SplatNode))

      t = temp
      c.conditions.each_with_index { |w, i| @edits[w] = -> { when_text(c, w, i, t) } }
      @edits[c] = -> { "(#{t} = (#{text(c.predicate)}); #{render(c.predicate.location.end_offset, c.location.end_offset, [*c.conditions, c.else_clause].compact)})" }
    end

    def test_text(c, e, v)
      if e.is_a?(Prism::SplatNode)
        x = temp
        return "Array(#{text(e.expression)}).any? { |#{x}| #{eqq(e, x, v)} }"
      end
      return super unless maybe_regexp?(e)
      return eqq(e, text(e), v) if regexp_literal?(e)
      return eqq(e, left_text(e), v) if read_only?(e) || e.is_a?(Prism::ConstantReadNode)

      x = temp
      "(#{x} = #{left_text(e)}; #{eqq(e, x, v)})"
    end

    # --- ブロック ---

    # `s.match(re) { |m| … }`。当たればブロックの値、当たらなければ nil
    def match_block(n, as)
      b = n.block
      return unless b.is_a?(Prism::BlockNode) && as.size == 1 && descendants(b).none?(Prism::BreakNode)

      t = temp
      @edits[n] = -> { "(#{t} = #{text(n.receiver)}.match(#{text(as[0])}); #{t}.nil? ? nil : [#{t}].map #{text(b)}[0])" }
    end

    # `s.gsub(re).with_index { |m, i| … }`
    def with_index(n)
      g = n.receiver
      b = n.block
      as = n.arguments&.arguments || []
      return unless g.is_a?(Prism::CallNode) && %i[gsub gsub!].include?(g.name) && g.receiver && g.block.nil? && !g.safe_navigation? && !n.safe_navigation? && g.arguments&.arguments&.size == 1
      return unless b.is_a?(Prism::BlockNode) && as.size <= 1 && as.all?(Prism::IntegerNode) && !heredocs_in?(n) && descendants(b).none? { |x| x.is_a?(Prism::BreakNode) || x.is_a?(Prism::RedoNode) }

      ps = b.parameters
      return unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && (q = ps.parameters) && q.requireds.size == 2 && q.requireds.all?(Prism::RequiredParameterNode) && q.compact_child_nodes.size == 2
      m, i = q.requireds.map(&:name)
      # 番号の変数がブロックの外にもあれば、書き換えると外の変数を変える
      return if visible?(i, b)

      k = temp
      @edits[n] = lambda do
        "(#{k} = #{(as[0]&.value || 0) - 1}; #{text(g)} #{@src.byteslice(b.opening_loc.start_offset, b.opening_loc.length)} |#{m}| #{i} = (#{k} += 1); #{render(ps.location.end_offset, b.location.end_offset, [b.body].compact)})"
      end
    end

    def visible?(name, n)
      while (n = @parent[n])
        return true if n.respond_to?(:locals) && n.locals.include?(name)
        return false if n.is_a?(Prism::DefNode)
      end
      false
    end

    def within_node?(n, outer)
      n = @parent[n] while n && !n.equal?(outer)
      !n.nil?
    end

    # --- `$~` を後で読むか ---

    # n が書いた `$~` を、読まないうちに必ずほかのものが書くか、だれも読まないか
    def unread_after?(n, scope, reads)
      reads = reads.reject { |r| set_by_block_call?(r, n, scope) }
      at = n.location.end_offset
      up = n
      until up.nil? || up.equal?(scope)
        child = up
        up = @parent[up]
        # くり返しやブロックの中なら、前にある読み取りにも戻る
        return false if [Prism::BlockNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { up.is_a?(_1) } && reads.any? { |r| within_node?(r, up) }
        next unless up.is_a?(Prism::StatementsNode)

        # n と同じ文の中の読み取り
        return false if reads.any? { |r| within_node?(r, child) && r.location.start_offset > at }

        up.body.drop_while { |s| !s.equal?(child) }.drop(1).each do |s|
          rs = reads.select { |r| within_node?(r, s) }
          w = first_match(s)
          return true if w && rs.all? { |r| r.location.start_offset > w.location.start_offset }
          return false if rs.any?
        end
      end
      true
    end

    # `s.gsub(re) { $1 }` のブロックの中の読み取り r。ブロックに入るたびに `$~` が決まるので、ブロックの外の n が書いた値は見えない
    def set_by_block_call?(r, n, scope)
      until r.nil? || r.equal?(scope)
        up = @parent[r]
        return true if r.is_a?(Prism::BlockNode) && up.is_a?(Prism::CallNode) && BLOCK_SETTERS.include?(up.name) && up.receiver && up.arguments && !within_node?(n, r)

        r = up
      end
      false
    end

    # 文 s を動かすと必ず通る `=~`・`match` か、`$~` を書く形にするもの
    def first_match(s)
      case s
      when Prism::MatchWriteNode then s
      when Prism::IfNode, Prism::UnlessNode then first_match(s.predicate)
      when Prism::LocalVariableWriteNode then first_match(s.value)
      when Prism::ParenthesesNode then s.body.is_a?(Prism::StatementsNode) ? first_match(s.body.body[0]) : nil
      when Prism::CallNode
        s if s.receiver && !s.safe_navigation? && ((%i[=~ !~].include?(s.name) && (regexp?(s.receiver) || regexp?(s.arguments&.arguments&.first))) || (s.name == :match && s.block.nil? && regexp?(s.arguments&.arguments&.first)))
      end
    end
  end
end
