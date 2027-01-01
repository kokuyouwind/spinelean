# frozen_string_literal: true

require_relative "source_rewrite"
require_relative "source_rewrite_native_super"

# ast.rb の続き。Ruby が暗黙に呼ぶ名前のメソッド（`to_str`・`to_ary`・`coerce`・`method_missing` など）を定義したクラスのあるプログラムの読み方
# （信頼する基盤。docs/decisions/2026-12-29-implicit-names.md）。
#
# 書き換え（ConvertPass など）で読めないときだけ使う。読んだ AST の、組み込みがこれらを尋ねうるところを、尋ねてから動く内部の呼び出し
# `%im(:kind, …)`（Eval.lean の `implicitO`）で包み、クラスに印（`%implicit`）を付ける。
module SpinelAst
  module Implicit
    MARK = "%implicit"
    # 意味論が呼ぶところを、文面で書き出す段。この読み方では使わない
    DROPPED = [SourceRewrite::ConvertPass, SourceRewrite::ToAryPass, SourceRewrite::CoercePass, SourceRewrite::ToProcPass, SourceRewrite::MissingPass].freeze
    PASSES = SourceRewrite::PASSES.flat_map { |k| k == SourceRewrite::MissingPass ? [SourceRewrite::NativeSuperPass] : DROPPED.include?(k) ? [] : [k] }.freeze
    # ほかの段があきらめるファイルで試す、意味を変えない段だけの並び
    NARROW = [SourceRewrite::NativeSuperPass, SourceRewrite::ParameterPass].freeze
    HOOKS = %w[method_missing respond_to? respond_to_missing?].freeze
    CONVERSIONS = %w[to_str to_ary to_int to_hash to_proc to_path to_io to_sym to_regexp coerce].freeze
    # 値を1つずつブロックに渡すもの（受け手が、値を2つ渡す Enumerator のときを除く）
    ONE = %w[each map collect flat_map collect_concat reverse_each each_entry].freeze
    # いつも値を2つ以上渡すもの
    PAIRS = %w[each_with_index with_index each_with_object with_object each_pair inject reduce sort sort! merge merge! update].freeze
    # `%conv` のうち、値に何も尋ねないもの
    QUIET = %w[%to_s %inspect %class %freeze %spinel %class_const %is_a %same %made %made_plus %deref %msg %freeze_class].freeze
    # ファイルのクラスのオブジェクトの変換を、意味論が自分で呼ぶもの（method_missing などには尋ねない）
    KNOWN = %w[Integer Integer? Float Float? String Array].freeze
    # ブロックの値の配列を並べるもの。`to_ary` を尋ねる
    FLAT = %w[flat_map collect_concat].freeze
    # ブロックの値どうしを比べるか足すもの。値に `coerce`・`to_ary` などを尋ねる
    COMPARED = %w[sort sort! sort_by sort_by! min max minmax min_by max_by minmax_by sum].freeze
    LITERAL = %w[int float str sym nil true false].freeze
    # 引数がなければ、受け手の要素にも何も尋ねないもの
    ALONE = %w[to_s inspect class length first last pop shift clear dup clone freeze nil? reverse keys values message empty? hash object_id
               each map times to_i to_f abs even? odd? zero? chars bytes upcase downcase strip name lines].freeze

    # 文字の集まりを並べるメソッド。CRuby は1つ変換するごとに範囲（`c-a`）を調べるが、意味論は全部変換してから調べる
    SETS = %w[count delete delete! squeeze squeeze!].freeze

    module_function

    # この読み方が要る名前を、ファイルのクラスが定義しているか
    def wanted?(prog) = prog.any? { |c| c[:t] == "class" && !c[:struct] && names(c).any? { SpinelAst::RESERVED_MEMBERS.include?(_1) } } || SpinelAst.reserved_member?(prog)

    def names(c) = c[:members].map { _1[:name] }

    # 読んだプログラムに、尋ねる呼び出しと印を足す
    def mark(prog)
      # クラスの値に暗黙に尋ねる形は、意味論にない
      raise Unsupported, "a class function that Ruby calls implicitly" if prog.any? { |c| c[:t] == "class" && (c[:smethods] || []).any? { |m| (SpinelAst::RESERVED_MEMBERS - %w[hash eql? inspect]).include?(m[:name]) } }

      Marker.new(prog).run
    end

    class Marker
      def initialize(prog)
        @prog = prog
        @classes = prog.select { _1[:t] == "class" }
        members = @classes.flat_map { Implicit.names(_1) }
        @defined = (members + prog.select { _1[:t] == "def" }.map { _1[:name] }).uniq
        @hooks = members.intersect?(HOOKS)
        @ary = @hooks || members.include?("to_ary")
        @proc = @hooks || members.include?("to_proc")
        @shown = members.include?("to_s")
        @file_classes = @classes.map { _1[:name] }
        @temps = 0
        @yields_one = one_value?
        @handed = {}.compare_by_identity
      end

      def run
        @prog.map do |s|
          s = walk(s)
          next s unless s[:t] == "class" && !SpinelAst::OPEN_CLASSES.key?(s[:name]) && s[:members].any?

          s.merge(members: s[:members] + shown(s) + [{ t: "reader", name: MARK }])
        end
      end

      private

      # 既定の `inspect` は、自作の `respond_to?` に `instance_variables_to_inspect` を尋ねる。尋ねるところは意味論にないので、来たら止める
      def shown(c)
        return [] unless Implicit.names(c).include?("respond_to?")

        up = c
        while up
          return [] if Implicit.names(up).include?("inspect")

          up = @classes.find { |k| k[:name] == up[:parent] && !k.equal?(up) }
        end

        [{ t: "def", name: "inspect", params: [], body: oom("inspect of an object with its own respond_to?") }]
      end

      def nodes(j, &block)
        case j
        when Hash
          yield j if j[:t]
          j.each_value { nodes(_1, &block) }
        when Array then j.each { nodes(_1, &block) }
        end
      end

      # ブロックを受け取るメソッドが、どれも値を1つだけ渡すか
      def one_value?
        ok = true
        nodes(@prog) do |j|
          ok = false if j[:t] == "yield" && j[:args].size != 1
          ok = false if j[:t] == "send" && %w[call () yield === [] curry arity parameters lambda? %splat].include?(j[:name]) && j[:args].size != 1 && j[:name] != "[]"
          # instance_exec が渡す値の数。先頭は、self にするもの
          ok = false if j[:t] == "send" && (j[:name] == "%exec" && j[:args].size != 2 || j[:name] == "%exec_main" && j[:args].size != 1 || j[:name] == "%exec_splat")
        end
        ok
      end

      def im(kind, *args) = { t: "call", name: "%im", args: [{ t: "sym", v: kind }, *args] }
      # 尋ねるかを決めていないところに渡す値
      def none(why, value) = im("none", { t: "str", v: why }, value)
      def sym(v) = { t: "sym", v: }
      def seq(*es) = es.reverse.reduce { |acc, e| { t: "seq", first: e, second: acc } }
      def literal?(j) = LITERAL.include?(j[:t])
      # 2度評価しても同じ式
      def still?(j) = literal?(j) || %w[var self const ivar cvar].include?(j[:t])

      def walk(j)
        case j
        when Array then j.map { walk(_1) }
        when Hash then j[:t] || j.key?(:body) ? node(j) : j
        else j
        end
      end

      # 組み込みのメソッドや内部の呼び出し（`%lazy_e`・`%slice_when_e` など）に渡すブロック。値を1つずつ渡すとは限らない
      def handed(args)
        args.each do |a|
          @handed[a] = true if a[:t] == "proc"
          handed(a[:elems]) if a[:t] == "array"
        end
      end

      def deep(j) = j.to_h { |k, v| [k, v.is_a?(Hash) || v.is_a?(Array) ? walk(v) : v] }

      def node(j)
        case j[:t]
        when "send"
          handed([j[:recv], *j[:args]]) if j[:name].start_with?("%")
          send(deep(j))
        when "binop", "op_call"
          j = deep(j)
          # `ary * "-"` は `ary.join("-")` なので、要素に変換を尋ねる
          return j if literal?(j[:rhs]) && !(j[:op] == "*" && j[:rhs][:t] == "str") && !@hooks && !@defined.include?(j[:op]) || literal?(j[:lhs]) && literal?(j[:rhs])

          same_first(j[:op], j[:lhs], j[:rhs]) || im("send", sym(j[:op]), j[:lhs], j[:rhs])
        when "call"
          j = deep(j)
          # `&v` の書き換え（BlockArgumentPass）が v を調べる関数。変換は意味論が先にする
          return j.merge(args: j[:args].map { literal?(_1) ? _1 : im("proc", _1) }) if j[:name] == "__sr_block_check"

          j[:name] == "__sr_format" ? format(j) : j
        when "range"
          j = deep(j)
          j.to_h { |k, v| [k, v.is_a?(Hash) && !literal?(v) ? none("a Range", v) : v] }
        when "neg"
          j = deep(j)
          e = j.values.find { _1.is_a?(Hash) }
          literal?(e) || !(@hooks || @defined.include?("-@")) ? j : im("send", sym("-@"), e)
        when "puts"
          j = deep(j)
          j[:args].all? { literal?(_1) || _1[:t] == "interp" } ? j : im("puts", *j[:args])
        when "print"
          j = deep(j)
          j[:args].all? { literal?(_1) || _1[:t] == "interp" } ? j : im("print", *j[:args])
        when "masgn"
          j = deep(j)
          return j if j[:values].size != 1 || !@ary || j[:values][0][:t] == "array" || literal?(j[:values][0])

          j.merge(values: [im("ary", j[:values][0])])
        when "send_block"
          b = block(j, j[:name], j[:recv])
          j = deep(b)
          checked(j, b[:params] == ["%one"]) { _1 }
        when "call_block" then deep(block(j, j[:name], nil))
        when "proc"
          deep(j[:lambda] ? j : block(j, @handed.key?(j) ? "%" : nil, nil))
        when "send_proc"
          handed([j[:block]]) unless ONE.include?(j[:name]) || @defined.include?(j[:name])
          j = deep(j)
          if @ary && FLAT.include?(j[:name])
            return oom("flat_map with a block given with &") unless j[:block][:t] == "proc" && !j[:block][:lambda]

            j = j.merge(block: j[:block].merge(body: valued(j[:block][:body], "ary")))
          end
          if COMPARED.include?(j[:name]) || j[:name] == "to_h"
            return oom("#{j[:name]} with a block given with &") unless j[:block][:t] == "proc" && !j[:block][:lambda]

            j = j.merge(block: j[:block].merge(body: valued(j[:block][:body], j[:name] == "to_h" ? "one" : "none", { t: "str", v: j[:name] })))
          end
          checked(j) { |x| x.merge(block: passed(x[:block])) }
        when "call_proc"
          j = deep(j)
          j.merge(block: passed(j[:block]))
        when "raise_v"
          j = deep(j)
          j.merge(value: none("raise", j[:value]))
        when "raise_c"
          j = deep(j)
          # 読む側が書き足した、名前になるかの検査。名前には `to_str` を尋ねる
          if j[:msg][:t] == "interp" && j[:msg][:parts].last&.dig(:v) == " is not a symbol nor a string"
            nodes(j[:msg]) { |x| return seq(none("a method name", x), j) if x[:t] == "var" && x[:name].start_with?(SourceRewrite::PREFIX) }
          end
          literal?(j[:msg]) || j[:msg][:t] == "interp" ? j : j.merge(msg: none("raise", j[:msg]))
        when "case"
          subject = j[:subject]
          j = deep(j)
          j[:arms].flatten.all? { |p| %w[int sym nil].include?(p[:t]) } || literal?(subject) ? j : j.merge(subject: none("case", j[:subject]))
        when "new"
          j = deep(j)
          @file_classes.include?(j[:class]) ? j : j.merge(args: j[:args].map { literal?(_1) ? _1 : none("#{j[:class]}.new", _1) })
        else deep(j)
        end
      end

      def oom(why) = { t: "send", recv: { t: "nil" }, name: "%oom:#{why}", args: [] }

      def aset(j)
        vars = [j[:recv], *j[:args]].map do |e|
          v = "%im#{@temps += 1}"
          [{ t: "assign", name: v, value: e }, { t: "var", name: v }]
        end
        seq(*vars.map(&:first), im("send", sym("[]="), *vars.map(&:last)), vars.last[1])
      end

      # Comparable の `==` は、`<=>` の前に同じものかを見る。意味論が暗黙に呼ぶ `==` は見ないので、先に書き出す
      def same_first(op, l, r)
        return unless %w[== !=].include?(op) && (ks = @classes.select { _1[:includes]&.include?("Comparable") }.map { _1[:name] }.uniq).any? && ![l, r].any? { literal?(_1) }

        a, b = Array.new(2) { "%im#{@temps += 1}" }
        va, vb = [a, b].map { { t: "var", name: _1 } }
        own = ks.map { |k| { t: "is_a", recv: va, class: k } }.reduce { |x, y| { t: "or", lhs: x, rhs: y } }
        seq({ t: "assign", name: a, value: l }, { t: "assign", name: b, value: r },
            { t: "if", cond: { t: "and", lhs: own, rhs: { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%same" }, va, vb] } }, then: { t: op == "==" ? "true" : "false" }, else: im("send", sym(op), va, vb) })
      end

      def passed(e) = !@proc || %w[proc sym nil].include?(e[:t]) ? e : im("proc", e)

      # `f % x` の `x` には、`to_ary` を尋ねる（FormatPass は `x.is_a?(Array) ? x : [x]` を渡す）
      def format(j)
        list = j[:args][1]
        return j unless @ary && list && list[:t] == "if" && list[:else][:t] == "array" && list[:else][:elems] == [list[:then]]

        v = { t: "var", name: "%im#{@temps += 1}" }
        j.merge(args: [j[:args][0], seq({ t: "assign", name: v[:name], value: im("ary", list[:then]) }, list.merge(cond: list[:cond].merge(recv: v), then: v)), *j[:args][2..]])
      end

      def send(j)
        name = j[:name]
        args = j[:args]
        args = [args[0], none("#{name} with some sets", args[1])] if SETS.include?(name) && args.size == 2 && !literal?(args[1]) && !fine_set?(args[0])
        return im("named", sym(name), j[:recv], args[0], none("#{args[0][:v]} with some sets", args[1])) if name == "%splat" && args.size == 2 && SETS.include?(args[0][:v])
        return conv(j) if name == "%conv"
        return im("absent", j[:recv], args[0]) if name == SourceRewrite::NativeSuperPass::ABSENT
        return im("named", sym(name), j[:recv], *args) if %w[send __send__ public_send %splat].include?(name)
        return j.merge(recv: none(name.delete_prefix("%lit_"), j[:recv])) if %w[%lit_min %lit_max].include?(name)
        return j if name.start_with?("%") && name != "%format" && !(name == "%tilde" && @hooks)
        return oom("#{name} without a block beside to_ary") if @ary && FLAT.include?(name)
        # 代入の値は、代入した値
        return aset(j) if name == "[]=" && @hooks
        # 自作のクラスの中の、そのクラスのメソッドの呼び出し。なければ意味論が method_missing に渡す
        return j if j[:recv][:t] == "self" && @defined.include?(name) && !SpinelAst::TOP_RESERVED.include?(name)
        return j if literal?(j[:recv]) && args.all? { literal?(_1) }
        return j if args.empty? && ALONE.include?(name) && !(@hooks && SpinelAst::TOP_RESERVED.include?(name) && !%w[to_s inspect class dup clone freeze hash object_id].include?(name))

        im("send", sym(name), j[:recv], *args)
      end

      # 範囲の誤りがないとわかる文字の集まり
      def fine_set?(j) = j[:t] == "str" && j[:v].is_a?(String) && !j[:v].include?("-")

      def conv(j)
        tag, *args = j[:args]
        kind = tag[:v]
        return j if tag[:t] != "str" || QUIET.include?(kind) || args.all? { literal?(_1) }
        return im("eq", *args) if kind == "%nest_eq"
        return im("find", *args) if kind == "%nest_find"
        # `eql?` と `rehash` は、変換を尋ねない
        return j if %w[%nest_eql %rehash %shown %root_inspect %root_to_s].include?(kind)
        return j.merge(args: [tag, im("size", args[0])]) if %w[%array_size %array_new].include?(kind) && args.size == 1

        # `Integer(x)` は、to_int の中から外のメソッドを終わらせる `return`・`break` を捨てて、to_i へ進む
        known = KNOWN.include?(kind) && !(kind.start_with?("Integer") && leaping?)
        j.merge(args: [tag, *args.map { literal?(_1) ? _1 : (known ? im("hooks", _1) : none(kind, _1)) }])
      end

      # lambda でない Proc の中に、外へ飛ぶ `return`・`break` があるか
      def leaping?
        return @leaping unless @leaping.nil?

        rest = [[@prog, false]]
        until rest.empty?
          j, inside = rest.pop
          case j
          when Array then j.each { |x| rest << [x, inside] }
          when Hash
            return @leaping = true if inside && %w[return break].include?(j[:t])

            inside = j[:t] == "proc" ? !j[:lambda] : inside && j[:t] != "def"
            j.each_value { |x| rest << [x, inside] if x.is_a?(Array) || x.is_a?(Hash) }
          end
        end
        @leaping = false
      end

      # ブロックつきの呼び出しの前に、受け手と引数を確かめる
      def checked(j, one = false)
        parts = [j[:recv], *j[:args]]
        first = parts.map do |e|
          next [nil, e] if still?(e)

          v = "%im#{@temps += 1}"
          [{ t: "assign", name: v, value: e }, { t: "var", name: v }]
        end
        # 前の部分を変数で読むのは、後の部分がそれを変えないときだけ
        if first.each_cons(2).any? { |a, b| a[0].nil? && !literal?(a[1]) && b[0] } || first.each_with_index.any? { |a, i| i.positive? && a[0] && first[0...i].any? { |b| b[0].nil? && !literal?(b[1]) } }
          first = parts.map do |e|
            next [nil, e] if literal?(e)

            v = "%im#{@temps += 1}"
            [{ t: "assign", name: v, value: e }, { t: "var", name: v }]
          end
        end
        vs = first.map(&:last)
        kind = one ? "block1" : "block"
        seq(*first.filter_map(&:first), im(kind, sym(j[:name]), *vs), yield(j.merge(recv: vs[0], args: vs[1..])))
      end

      # 引数が2つ以上のブロックに、値が1つだけ渡されたら、to_ary を尋ねる
      def block(j, name, recv)
        body = j[:body]
        body = valued(body, "ary") if @ary && FLAT.include?(name)
        body = valued(body, "none", { t: "str", v: name }) if COMPARED.include?(name)
        body = valued(body, "one", { t: "str", v: name }) if name == "to_h"
        ps = j[:params]
        return j.merge(body:) if !@ary || ps.size < 2 || (PAIRS - @defined).include?(name) || pairs?(recv, PAIRS - @defined)

        cells = false
        nodes(j[:body]) { |x| cells = true if %w[cvar cassign].include?(x[:t]) && ps.include?(x[:name]) }
        own = name.nil? || @defined.include?(name)
        if !cells && !PAIRS.include?(name) && !pairs?(recv) && (own ? @yields_one : ONE.include?(name))
          set = { t: "masgn", targets: ps.map { { t: "var", name: _1 } }, values: [{ t: "var", name: "%one" }] }
          return j.merge(params: ["%one"], locals: ["%one"] + (j[:locals] || ps), body: seq(set, body))
        end
        # 値を1つ渡されたか、2つ目に nil を渡されたかがわからない
        j.merge(body: seq(im("lone", *ps.map { { t: "var", name: _1 } }), body))
      end

      # 値を2つ渡す Enumerator とわかる受け手か（読む側が変数に入れたものも）
      def pairs?(recv, names = PAIRS)
        case recv
        in { t: "seq", second: } then pairs?(second, names)
        in { t: "assign", value: } then pairs?(value, names)
        in { t: "send", name: } then names.include?(name)
        else false
        end
      end

      # ブロックの値（`next v` の値も）を、内部の呼び出し `kind` に通す
      def valued(body, *kind) = im(*kind, nexts(body) { im(*kind, _1) })

      def nexts(j, &wrap)
        case j
        when Array then j.map { nexts(_1, &wrap) }
        when Hash
          return j if %w[send_block call_block proc while do_while].include?(j[:t]) && !contains_next?(j)
          raise Unsupported, "next in a loop or a block inside a block whose value is converted" if %w[send_block call_block proc while do_while].include?(j[:t])

          out = j.to_h { |k, v| [k, nexts(v, &wrap)] }
          j[:t] == "next" ? out.merge(value: wrap[out[:value]]) : out
        else j
        end
      end

      def contains_next?(j)
        nodes(j) { |x| return true if x[:t] == "next" }
        false
      end
    end
  end
end
