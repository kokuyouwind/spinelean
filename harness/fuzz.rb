#!/usr/bin/env ruby
# frozen_string_literal: true

# 意味論をオラクルにした Spinel のランダム差分テスト。
#
#   ruby harness/fuzz.rb [--seed S] [--count N] [--jobs J] [--depth D] [--no-shrink] [--smoke]
#   ruby harness/fuzz.rb --replay S:I        # 1つだけ生成して結果を詳しく出す
#   ruby harness/fuzz.rb --procs ...         # すべてのプログラムで Proc を作る（段階13）
#
# 1. harness/fuzz_gen.rb でサブセット内のランダムなプログラムを作る（シードで再現できる）
# 2. Ruby ソースに直し、Prism で JSON にしたものがプログラム生成器の AST と一致するかを確かめる
# 3. CRuby / Spinel / Lean(cruby) / Lean(spinel) で実行して、stdout・終了ステータス・例外クラスを比べる
# 4. 分類する（classify）。既知の差分以外は、分類が変わらない範囲で縮小（shrink）して
#    build/fuzz/findings/ に書き出す
#
# 生成したプログラムは build/fuzz/ の中でだけ実行する。
# --smoke（make check 用）は、既知でない分類が1つでも出たら終了ステータス 1。

require "optparse"
require_relative "runners"
require_relative "fuzz_gen"

module Fuzz
  TIMEOUT = 10

  # 分類。kind は ok / known / finding / inconclusive。
  # category は CLAUDE.md の4分類（Spinel のバグ / 意図的な仕様差 / CRuby 固有の挙動 / 意味論の誤り）に対応させる。
  # class_key（分類キー）は分類名と詳細の組。縮小と重複の判定に使う。
  Verdict = Struct.new(:kind, :name, :category, :detail, keyword_init: true) do
    def class_key = "#{name}|#{detail}"
  end

  CATEGORY = {
    "agree" => "一致",
    "spinel-int64-overflow" => "意図的な仕様差（README: Integer overflow。Spinel は int64 を超えると RangeError）",
    "spinel-no-range-error" => "要確認（Lean の Spinel モードは RangeError だが、Spinel は CRuby と同じ結果。自動 Bignum 昇格なら意図的な仕様差、そうでなければ Spinel のバグか意味論の誤り）",
    "spinel-differs" => "Spinel のバグ候補（Spinel が CRuby とも Lean の Spinel モードとも違う。意味論の誤りの可能性も残る）",
    "spinel-compile-error" => "Spinel のバグ候補（CRuby で動くサブセット内のプログラムをコンパイルできない）",
    "cruby-specific" => "CRuby 固有の挙動の候補（CRuby だけが Lean の両モードと Spinel と違う）",
    "semantics-cruby" => "意味論の誤りの候補（Lean の CRuby モードが CRuby と違う）",
    "semantics-spinel" => "意味論の誤りの候補（Lean の Spinel モードが Spinel と違う）",
    "harness" => "ハーネスの誤り（プログラム生成器の AST と Prism の再パースが違う）",
    "spinel-order-like" => "Spinel のバグ候補（評価順のバグの変種らしい。RangeError と ZeroDivisionError のどちらが先かだけが違う。要確認）",
    "spinel-out-of-model" => "意味論の対象外（while・ブロックを含むプログラムの整数のあふれ。Spinel は Bignum に昇格しうるので、Lean の Spinel モードは挙動を定めない。docs/decisions/2026-11-30-while.md）",
    "inconclusive" => "判定できない（時間切れ・fuel 切れ）",
  }.freeze

  module_function

  def verdict(kind, name, detail = "")
    Verdict.new(kind:, name:, category: CATEGORY.fetch(name), detail:)
  end

  def classify(r)
    c, s, lc, ls = r.values_at(:cruby, :spinel, :lean_cruby, :lean_spinel)
    if [c, s, lc, ls].any? { %w[Timeout LeanOutOfFuel].include?(_1.exc) }
      return verdict(:inconclusive, "inconclusive", [c, s, lc, ls].map(&:exc).join(","))
    end
    return verdict(:finding, "spinel-compile-error", s.exc.to_s.sub(/\A.*?:\s*/, "").strip) if s.exc.to_s.start_with?("SpinelCompileError")

    h = ->(x) { x.to_h }
    if h[lc] != h[c]
      # CRuby だけが他と違う（Lean の両モードは同じ結果で、Spinel もそれに一致）
      return verdict(:finding, "cruby-specific", "cruby=#{c.exc.inspect}") if h[ls] == h[s] && h[lc] == h[ls]

      return verdict(:finding, "semantics-cruby", "cruby=#{c.exc.inspect} lean=#{lc.exc.inspect}")
    end
    # ここから CRuby と Lean(cruby) は一致している
    if h[ls] == h[s]
      return verdict(:ok, "agree") if h[s] == h[c]
      return verdict(:known, "spinel-int64-overflow") if s.exc == "RangeError"

      return verdict(:finding, "semantics-spinel", "both=#{s.exc.inspect} cruby=#{c.exc.inspect}")
    end
    # Lean(spinel) と Spinel が違う
    # Lean の Spinel モードが対象外（昇格しうるあふれ）で、Spinel が RangeError か CRuby と同じ（昇格した）なら既知
    # 段階13: RangeError までの出力は CRuby の出力の先頭と一致しなければならない（Proc を含むプログラムはいつもここに来るので、
    # 出力の比較を落とさない）
    if ls.exc == "LeanOutOfModel" && (h[s] == h[c] || (s.exc == "RangeError" && c.stdout.start_with?(s.stdout)))
      return verdict(:known, "spinel-out-of-model")
    end
    if h[s] == h[c]
      return verdict(:finding, "spinel-no-range-error") if ls.exc == "RangeError"

      # Spinel は CRuby と同じなのに、Lean の Spinel モードだけが違う
      return verdict(:finding, "semantics-spinel", "spinel=cruby lean=#{ls.exc.inspect}")
    end
    # Spinel が CRuby とも Lean の Spinel モードとも違う
    verdict(:finding, "spinel-differs", "spinel=#{s.exc.inspect} lean=#{ls.exc.inspect}")
  end

  # ---- 既知の Spinel のバグ ----
  #
  # 「Spinel のバグ候補」を、既知のバグで説明できるかを確かめる。
  # バグを真似るようにプログラムを書き換えて Lean(spinel) で評価し、それが Spinel の結果と一致したら
  # そのバグとみなす（書き換えは意味論の外にある、診断のための道具。証明とは関係しない）。
  KNOWN_BUGS = [
    { id: "call-args-right-to-left", transforms: %i[rtl_calls],
      report: "reports/2026-11-29-call-argument-evaluation-order.md" },
    { id: "const-divisor-wraps", transforms: %i[wrap_const_divisor],
      report: "reports/2026-11-29-constant-divisor-overflow-wraps.md" },
    { id: "call-args-right-to-left+const-divisor-wraps", transforms: %i[wrap_const_divisor rtl_calls],
      report: "（上の2つの組み合わせ）" },
    { id: "binop-nil-arg-checked-first", transforms: %i[rtl_calls_checked],
      report: "reports/2026-12-01-binop-nil-arg-checked-first.md" },
    { id: "blockless-yield-skips-args", transforms: %i[skip_blockless_yield_args],
      report: "reports/2026-12-01-blockless-yield-skips-args.md" },
    { id: "hash-fetch-default-lazy", transforms: %i[lazy_fetch_default],
      report: "reports/2026-12-01-hash-fetch-default-lazy.md" },
    # 段階35 で見つけた
    { id: "neg-proc-call-twice", transforms: %i[neg_pcall_twice],
      report: "reports/2026-12-02-neg-proc-call-twice.md" },
    { id: "range-each-break-endpoints", transforms: %i[range_endpoints_rtl],
      report: "reports/2026-12-02-range-each-break-endpoints.md" },
    # 段階36 で見つけた
    { id: "hash-literal-value-call-before-key", transforms: %i[hlit_value_call_arg_first],
      report: "reports/2026-12-02-hash-literal-value-call-before-key.md" },
  ].freeze

  def explain_known_bug(prog, spinel)
    KNOWN_BUGS.each do |bug|
      p2 = bug[:transforms].reduce(deep(prog)) { |acc, t| send(t, acc) }
      next if p2 == prog

      r = run_lean(JSON.generate(json_program(p2)), "spinel", timeout: TIMEOUT)
      # 段階35: Proc を含むプログラムでは、書き換えた後のあふれも Lean(spinel) の対象外になる（昇格しうるので）。
      # そこまでの出力が同じで Spinel が RangeError なら、そのバグで説明できたとみなす
      oom = r.exc == "LeanOutOfModel" && spinel.exc == "RangeError" && r.stdout == spinel.stdout
      next unless r.to_h == spinel.to_h || oom

      return Verdict.new(kind: :known, name: "spinel-bug:#{bug[:id]}",
                         category: "Spinel のバグ（既知。下書き: #{bug[:report]}）", detail: "")
    end
    nil
  end

  # コンパイルエラーを、プログラムを書き換えるとコンパイルできるかで既知のバグに分類する（書き換えたプログラムは実行結果を比べない。
  # コンパイルできるかだけを見る）。
  #
  # - バグ4: ブロックなしでしか呼ばないメソッドの `yield` の値の型が決まらず、その値を `puts` の引数や演算に使うと
  #   Spinel がコンパイルを断るか、型の合わない C を出す（reports/2026-12-01-blockless-yield-untyped.md）。
  #   ブロックなしの呼び出し `k.yN(e)` をすべて `k.yN(e) { |__y| 0 }` に書き換える
  # - バグ5（段階17）: yield の値が nil になりうる Integer などのとき、`return` するブロックを渡すと、Spinel が
  #   return の後に int の 0 を置いて型の合わない C を出す（reports/2026-12-01-yield-block-return-nilable.md）。
  #   `yield` で呼ばれるブロックの `return (e) if c` をすべて外す
  # - バグ6（段階17）: 別のメソッドに渡した proc の引数は Spinel では型が決まらず（sp_RbVal）、それを `yield` するメソッドに渡すと、
  #   `n / yield(x)` などの結果を Integer の変数に入れる型の合わない C を出す（reports/2026-12-01-proc-arg-yield-poly.md）。
  #   段階16 の `hN(q, e)` を `q.call(e)` に書き換える（proc をほかのメソッドに渡さなくする）
  COMPILE_BUGS = [
    { id: "blockless-yield-untyped", report: "reports/2026-12-01-blockless-yield-untyped.md",
      rewrite: ->(e) { e[0] == :kcall ? [:bcall, e[1], e[2], e[3], "__y", [[:int, 0]]] : e } },
    { id: "yield-block-return-nilable", report: "reports/2026-12-01-yield-block-return-nilable.md",
      rewrite: ->(e) { e[0] == :bcall ? [:bcall, e[1], e[2], e[3], e[4], e[5].reject { _1[0] == :ret }] : e } },
    { id: "proc-arg-yield-poly", report: "reports/2026-12-01-proc-arg-yield-poly.md",
      rewrite: ->(e) { e[0] == :call && e[2][0] == [:var, "q"] ? [:pcall, "q", e[2][1..]] : e } },
    { id: "hash-fetch-nilable-default", report: "reports/2026-12-01-hash-fetch-nilable-default.md",
      rewrite: ->(e) { e[0] == :hfetch ? [:hfetch, e[1], e[2], [:int, 0]] : e } },
    # 段階35: 段階17 の空の `{}`（段階18 は避けているが、段階17 は `{}` を作る）
    { id: "empty-hash-literal-string-key", report: "reports/2026-12-01-empty-hash-literal-string-key.md",
      rewrite: ->(e) { e[0] == :hlit && e[1].empty? && e[2].nil? ? [:hlit, [[[:int, 0], [:int, 0]]], nil] : e } },
    # 段階35: Bignum に昇格しうる Integer への chr・upto・downto（受け手と終わりを 0 に書き換えて、コンパイルできるかを見る）
    { id: "promoted-int-methods-refused", report: "reports/2026-12-02-promoted-int-methods-refused.md",
      rewrite: lambda { |e|
        if e[0] == :msend && e[3] == "chr" then [:str, "a"]
        elsif e[0] == :bloop && %w[upto downto].include?(e[2]) then [:bloop, [:int, 0], e[2], [[:int, 0]], *e[4..]]
        else e
        end
      } },
    # 段階37: メソッドが受け取ったブロックを一度も呼ばないとき、ブロックの引数の型が決まらず、それをほかで Integer で呼ばれる
    # メソッドに渡すと C がコンパイルできない（reports/2026-12-02-block-param-never-yielded.md）。ブロックの本体を 0 にする
    { id: "block-param-never-yielded", report: "reports/2026-12-02-block-param-never-yielded.md",
      rewrite: ->(e) { e[0] == :bpcall ? [:bpcall, e[1], e[2], e[3], [[:int, 0]]] : e } },
    # 段階36: 次の3つ。どれも reports/2026-12-02-*.md に下書きがある
    # - ブロックに値つきの break があり、そのメソッドが `p(yield(e))` を使うとき、break を返す呼び出しの結果を別のメソッド呼び出しに
    #   渡して代入すると、Integer の変数に RbVal を入れる C を出す。ブロックの break を外す
    { id: "yield-break-poly-result", report: "reports/2026-12-02-yield-break-poly-result.md",
      rewrite: lambda { |e|
        e[0] == :bcall ? [:bcall, e[1], e[2], e[3], e[4], e[5].reject { _1[0] == :jump && _1[1] == "break" }] : e
      } },
    # - `&b` の Proc の呼び出しの引数に、同じ Proc の呼び出しを含む式を入れ、そのメソッドを複数のブロックで呼ぶと、
    #   RbVal と int の型の合わない C を出す。入れ子の呼び出しを含む引数を 0 にする
    { id: "nested-block-call-arg", report: "reports/2026-12-02-nested-block-call-arg.md",
      rewrite: lambda { |e|
        next e unless e[0] == :pcall && e[2].any? { |a| a[0] == :bin && a.flatten(1).include?(:pcall) }

        [:pcall, e[1], e[2].map { |a| a[0] == :bin && a.flatten(1).include?(:pcall) ? [:int, 0] : a }]
      } },
    # - 昇格しうる Integer に `x *= a[i]`（配列の要素を op-assign）すると、sp_bigint_mul に int を渡す C を出す（`x = x * a[i]` は通る）。
    #   `x op= e` を `x = x op e` に書き換える
    { id: "opassign-promoted-index", report: "reports/2026-12-02-opassign-promoted-index.md",
      rewrite: ->(e) { e[0] == :opassign && e[3][0] == :index ? [:assign, e[1], [:bin, e[2], [:var, e[1]], e[3]]] : e } },
  ].freeze

  def explain_compile_error(prog, dir, name)
    # 1つの書き換えでコンパイルできるようになれば、そのバグ。だめなら2つの書き換えを重ねる（段階37: 複数のバグが重なるプログラム）
    COMPILE_BUGS.map { [_1] }.concat(COMPILE_BUGS.combination(2).to_a).each do |bugs|
      p2 = bugs.reduce(prog) { |acc, bug| map_prog(acc, &bug[:rewrite]) }
      next if p2 == prog

      id = bugs.map { _1[:id] }.join("+")
      src = File.join(dir, "#{name}-#{id}.rb")
      File.write(src, render(p2))
      s2 = run_spinel(src, dir, timeout: TIMEOUT)
      next if s2.exc.to_s.start_with?("SpinelCompileError")

      return Verdict.new(kind: :known, name: "spinel-bug:#{id}",
                         category: "Spinel のバグ（既知。下書き: #{bugs.map { _1[:report] }.join(", ")}）", detail: "")
    end
    nil
  end

  # 書き換えでは再現できないが、評価順のバグ（バグ1）の変種らしいもの。
  # Spinel は一部の引数を一時変数に先に出すことがあり、gcc の評価順も式ごとに違うので、評価順を正確には真似られない。
  # 「同じところまで出力して、RangeError と ZeroDivisionError のどちらが先に出るかだけが違う」ものに印を付ける。
  # 既知扱いにはしない（smoke では失敗にする。大きな実行で見つけたら手で確かめる）
  ORDER_EXC = %w[RangeError ZeroDivisionError].freeze

  def order_like(r)
    s, ls = r.values_at(:spinel, :lean_spinel)
    return nil unless s.stdout == ls.stdout && s.exc != ls.exc && ORDER_EXC.include?(s.exc) && ORDER_EXC.include?(ls.exc)

    verdict(:finding, "spinel-order-like", "spinel=#{s.exc} lean=#{ls.exc}")
  end

  def map_prog(prog, &f)
    m = prog[:methods].map { |d| d.merge(body: d[:body].map { map_stmt(_1, &f) }) }
    k = prog[:klass]&.then do |kl|
      kl.merge(methods: kl[:methods].map { |d| d.merge(body: d[:body].map { map_stmt(_1, &f) }) })
    end
    prog.merge(methods: m, klass: k, stmts: prog[:stmts].map { map_stmt(_1, &f) })
  end

  def map_stmt(s, &f)
    case s[0]
    when :assign then [:assign, s[1], map_expr(s[2], &f)]
    when :puts then [:puts, map_expr(s[1], &f)]
    when :ifputs then [:ifputs, map_expr(s[1], &f), map_expr(s[2], &f)]
    when :push then [:push, s[1], map_expr(s[2], &f)]
    when :each then [:each, s[1], s[2], s[3].map { map_stmt(_1, &f) }]
    when :times then [:times, map_expr(s[1], &f), s[2], s[3].map { map_stmt(_1, &f) }]
    when :reach then [:reach, map_expr(s[1], &f), map_expr(s[2], &f), s[3], s[4], s[5].map { map_stmt(_1, &f) }]
    when :bloop then f.call([:bloop, map_expr(s[1], &f), s[2], s[3].map { map_expr(_1, &f) }, s[4], s[5].map { map_stmt(_1, &f) }])
    when :dowhile then [:dowhile, s[1], s[2], s[3].map { map_stmt(_1, &f) }]
    when :hset then [:hset, s[1], map_expr(s[2], &f), map_expr(s[3], &f)]
    when :hdel then [:hdel, s[1], map_expr(s[2], &f)]
    when :heach then [:heach, s[1], s[2], s[3], s[4].map { map_stmt(_1, &f) }]
    when :jump then [:jump, s[1], map_expr(s[2], &f), s[3] && map_expr(s[3], &f)]
    when :ret then [:ret, map_expr(s[1], &f), map_expr(s[2], &f)]
    when :opassign then f.call([:opassign, s[1], s[2], map_expr(s[3], &f)])
    when :const_set then [:const_set, s[1], map_expr(s[2], &f)] # 段階38
    when :masgn then [:masgn, s[1], s[2].map { map_expr(_1, &f) }]
    else map_expr(s, &f)
    end
  end

  # 子を先に書き換えてから、そのノードに f を適用する
  def map_expr(e, &f)
    e2 = case e[0]
         when :bin then [:bin, e[1], map_expr(e[2], &f), map_expr(e[3], &f)]
         when :neg then [:neg, map_expr(e[1], &f)]
         when :p then [:p, map_expr(e[1], &f)]
         when :if then [:if, *e[1..3].map { map_expr(_1, &f) }]
         when :call then [:call, e[1], e[2].map { map_expr(_1, &f) }]
         when :arr then [:arr, e[1].map { map_expr(_1, &f) }]
         when :index then [:index, e[1], map_expr(e[2], &f), e[3]]
         when :map then [:map, e[1], e[2], map_expr(e[3], &f)]
         when :yield then [:yield, map_expr(e[1], &f)]
         when :send0 then [:send0, e[1], map_expr(e[2], &f)]
         when :bcall then [:bcall, e[1], e[2], e[3].map { map_expr(_1, &f) }, e[4], e[5].map { map_stmt(_1, &f) }]
         when :kcall then [:kcall, e[1], e[2], e[3].map { map_expr(_1, &f) }]
         when :and, :or then [e[0], map_expr(e[1], &f), map_expr(e[2], &f)]
         when :not then [:not, map_expr(e[1], &f)]
         when :incl then [:incl, e[1], e[2], e[3], map_expr(e[4], &f)]
         when :case then [:case, map_expr(e[1], &f), e[2], e[3].map { map_expr(_1, &f) }, map_expr(e[4], &f)]
         when :proc then [:proc, e[1], e[2], e[3].map { map_stmt(_1, &f) }]
         when :pcall then [:pcall, e[1], e[2].map { map_expr(_1, &f) }]
         when :bpcall then [:bpcall, e[1], e[2].map { map_expr(_1, &f) }, e[3], e[4].map { map_stmt(_1, &f) }]
         when :ppass then [:ppass, e[1], e[2].map { map_expr(_1, &f) }, e[3]]
         when :hlit then [:hlit, e[1].map { |k, v| [map_expr(k, &f), map_expr(v, &f)] }, e[2] && map_expr(e[2], &f)]
         when :hfetch then [:hfetch, e[1], map_expr(e[2], &f), map_expr(e[3], &f)]
         when :enum then [:enum, e[1], e[2], e[3], e[4] && map_expr(e[4], &f)]
         when :sbin then [:sbin, e[1], map_expr(e[2], &f), map_expr(e[3], &f)]
         when :msend then [:msend, e[1], map_expr(e[2], &f), e[3], e[4].map { map_expr(_1, &f) }]
         # 段階38
         when :symcase then [:symcase, map_expr(e[1], &f), e[2].map { |ps, b| [ps, map_expr(b, &f)] }, map_expr(e[3], &f)]
         when :shlit then [:shlit, e[1].map { |k, v| [k, map_expr(v, &f)] }]
         when :sfetch then [:sfetch, e[1], map_expr(e[2], &f), map_expr(e[3], &f)]
         else e
         end
    f.call(e2)
  end

  # バグ1: メソッド呼び出しの引数と、`/` `%` の両辺を右から左へ評価する
  # （生成した C が sp_f(a, b) / sp_idiv(a, b) / sp_imod(a, b) に式をそのまま渡し、評価順が未規定。
  #   gcc 13 では + - * と比較は左から評価されていた）。
  #   f(a, b)  →  (t2 = b; t1 = a; f(t1, t2))
  #   a % b    →  (t2 = b; t1 = a; t1 % t2)
  def rtl_calls(prog, check_arg: false)
    n = 0
    map_prog(prog) do |e|
      args, rebuild =
        if e[0] == :call && e[2].size >= 2 then [e[2], ->(vs) { [:call, e[1], vs] }]
        elsif e[0] == :bin && %w[/ %].include?(e[1]) then [e[2..3], ->(vs) { [:bin, e[1], *vs] }]
        end
      next e unless args

      temps = args.map { "__rtl#{n += 1}" }
      steps = temps.zip(args).reverse.map { |t, a| [:assign, t, a] }
      # 段階22: `/` `%` の右辺が nil なら、受け手を確かめる前に右辺を Integer に直そうとして TypeError になる
      # （sp_imod(sp_oint_val(a, "%"), sp_oint_arg(b)) の第2引数が先に評価される）。`0 + t2` で同じ TypeError を起こす
      steps.insert(1, [:bin, "+", [:int, 0], [:var, temps[1]]]) if check_arg && e[0] == :bin
      steps.reduce { |acc, st| [:seq, acc, st] }
           .then { [:seq, _1, rebuild.(temps.map { |t| [:var, t] })] }
    end
  end

  # 段階22: nil を受け手にした `nil % nil` などが、NoMethodError ではなく TypeError になる
  # （reports/2026-12-01-binop-nil-arg-checked-first.md。バグ1と同じく C の引数の評価順が原因）
  def rtl_calls_checked(prog) = rtl_calls(prog, check_arg: true)

  # バグ2: `/` `%` の右辺が変数も呼び出しも含まない式なら、コンパイル時に int64 のラップアラウンドで畳み込む
  # （あふれても RangeError にならない）。
  def wrap_const_divisor(prog)
    map_prog(prog) do |e|
      next e unless e[0] == :bin && %w[/ %].include?(e[1]) && e[3][0] != :int && (v = fold_wrapping(e[3]))

      [:bin, e[1], e[2], [:int, v]]
    end
  end

  # バグ5: ブロックなしで呼ばれたメソッドの `yield(e)` は、e を評価せずに LocalJumpError になる
  #   yield(e)  →  (if block_given? then yield(e) else yield(0) end)
  def skip_blockless_yield_args(prog)
    map_prog(prog) do |e|
      next e unless e[0] == :yield && e[1] != [:int, 0]

      [:if, [:block_given], e, [:yield, [:int, 0]]]
    end
  end

  # 段階18 で見つけた: キーがあるとき、Spinel は `h.fetch(k, d)` の既定値 d で起きる例外を出さない
  # （reports/2026-12-01-hash-fetch-default-lazy.md）。`h.key?(k) ? h[k] : d` に書き換える（k は2回評価するが、
  # 生成するプログラムのメソッドは出力をしないので、例外が同じなら結果は同じ）
  def lazy_fetch_default(prog)
    map_prog(prog) do |e|
      next e unless e[0] == :hfetch

      k = [:bin, "%", e[2], [:int, 5]]
      [:if, [:kcall, e[1], "key?", [k]], [:kcall, e[1], "[]", [k]], e[3]]
    end
  end

  # 段階36 で見つけた: Hash リテラルで、値が引数を2つ以上とる呼び出しのとき、Spinel はその最初の引数を、同じ組のキーより先に評価する
  # （reports/2026-12-02-hash-literal-value-call-before-key.md。Spinel が出す C の評価順の違いで、バグ1と同じ根）。
  # 手前の組は今までどおりの順に評価してから（temp に入れる）、その組の最初の引数、キー、値の残りの順にする。
  #   {k1 => v1, k2 => f(a, b)}  →  (t1 = k1; t2 = v1; t3 = a; t4 = k2; t5 = f(t3, b); {t1 => t2, t4 => t5})
  def hlit_value_call_arg_first(prog)
    n = 0
    map_prog(prog) do |e|
      next e unless e[0] == :hlit && e[2].nil?

      last = e[1].rindex { |_, v| v[0] == :call && v[2].size >= 2 }
      next e unless last

      steps = []
      pairs = e[1].each_with_index.map do |(k, v), i|
        next [k, v] if i > last

        v = v.dup
        if v[0] == :call && v[2].size >= 2
          t = "__hl#{n += 1}"
          steps << [:assign, t, v[2][0]]
          v = [:call, v[1], [[:var, t], *v[2][1..]]]
        end
        tk = "__hl#{n += 1}"
        tv = "__hl#{n += 1}"
        steps << [:assign, tk, k] << [:assign, tv, v]
        [[:var, tk], [:var, tv]]
      end
      steps.reduce { |acc, st| [:seq, acc, st] }.then { [:seq, _1, [:hlit, pairs, nil]] }
    end
  end

  # 段階35 で見つけた: `-q.call(e)` は Proc の呼び出しを2回行う（reports/2026-12-02-neg-proc-call-twice.md）
  #   -(q.call(e))  →  (q.call(e); -(q.call(e)))
  def neg_pcall_twice(prog)
    map_prog(prog) { |e| e[0] == :neg && e[1][0] == :pcall ? [:seq, e[1], e] : e }
  end

  # 段階35 で見つけた: `(a..b).each` の両端を右から評価し、ブロックに break があれば、繰り返しの後でもう一度両端を評価する
  # （reports/2026-12-02-range-each-break-endpoints.md。break で抜けたときは評価し直さないので、その場合は説明できない）
  #   (a..b).each { ... }  →  (t2 = b; t1 = a; (t1..t2).each { ... }; [b; a])
  def range_endpoints_rtl(prog)
    n = 0
    tr = lambda do |stmts|
      stmts.map do |s|
        next s unless s[0] == :reach

        t1 = "__rng#{n += 1}"
        t2 = "__rng#{n += 1}"
        body = s[5]
        steps = [[:assign, t2, s[2]], [:assign, t1, s[1]], [:reach, [:var, t1], [:var, t2], s[3], s[4], body]]
        steps += [s[2], s[1]] if body.any? { _1[0] == :jump && _1[1] == "break" }
        steps.reduce { |acc, st| [:seq, acc, st] }
      end
    end
    m = prog[:methods].map { |d| d.merge(body: tr.(d[:body])) }
    prog.merge(methods: m, stmts: tr.(prog[:stmts]))
  end

  def wrap64(x) = ((x + 2**63) % 2**64) - 2**63

  def fold_wrapping(e)
    case e[0]
    when :int then e[1]
    when :neg then (a = fold_wrapping(e[1])) && wrap64(-a)
    when :bin
      return nil unless ARITH.include?(e[1])

      a = fold_wrapping(e[2])
      b = fold_wrapping(e[3])
      return nil if a.nil? || b.nil? || (%w[/ %].include?(e[1]) && b.zero?)

      wrap64(a.public_send(e[1], b))
    end
  end

  # ---- プログラム生成器の AST → Lean の JSON（harness/ast.rb と同じ形） ----

  def json_expr(e)
    case e[0]
    when :int then { t: "int", v: e[1].to_s }
    when :float then SpinelAst.float_lit_json(e[1].to_s) # 段階6
    when :send0
      # 段階9: `round(3)` は桁数のリテラルを1つ取る round
      # 段階14: Integer の `floor(-k)`・`ceil(-k)`・`round(-k)`・`truncate(-k)`（負の桁数。値は Integer）
      if (m = e[1].match(/\A(round|floor|ceil|truncate)\((-?\d+)\)\z/)) # 段階13: floor(n)・ceil(n)
        json_send(json_expr(e[2]), m[1], [{ t: "int", v: m[2] }])
      else
        json_send(json_expr(e[2]), e[1], [])
      end
    when :true, :false, :nil then { t: e[0].to_s }
    when :var then { t: "var", name: e[1] }
    when :bin then { t: "binop", op: e[1], lhs: json_expr(e[2]), rhs: json_expr(e[3]) }
    when :neg then { t: "neg", arg: json_expr(e[1]) }
    when :p then { t: "p", args: [json_expr(e[1])] }
    when :if then { t: "if", cond: json_expr(e[1]), then: json_expr(e[2]), else: json_expr(e[3]) }
    when :call then { t: "call", name: e[1], args: e[2].map { json_expr(_1) } }
    when :assign then { t: "assign", name: e[1], value: json_expr(e[2]) }
    when :seq then { t: "seq", first: json_expr(e[1]), second: json_expr(e[2]) } # 診断用の書き換えだけが作る
    when :puts then { t: "puts", args: [json_expr(e[1])] }
    when :ifputs then { t: "if", cond: json_expr(e[1]), then: { t: "puts", args: [json_expr(e[2])] }, else: { t: "nil" } }
    # 段階4・5: 配列とブロック
    when :arr then { t: "array", elems: e[1].map { json_expr(_1) } }
    when :size then json_send({ t: "var", name: e[1] }, "size", [])
    when :index
      json_send({ t: "var", name: e[1] }, "[]", [{ t: "binop", op: "%", lhs: json_expr(e[2]), rhs: json_expr([:int, e[3]]) }])
    when :push then json_send({ t: "var", name: e[1] }, "push", [json_expr(e[2])])
    when :new then { t: "new", class: e[1], args: [] }
    when :yield then { t: "yield", args: [json_expr(e[1])] }
    when :block_given then { t: "block_given" }
    when :kcall then json_send({ t: "var", name: e[1] }, e[2], e[3].map { json_expr(_1) })
    when :jump
      { t: "if", cond: json_expr(e[2]), then: { t: e[1], value: e[3] ? json_expr(e[3]) : { t: "nil" } }, else: { t: "nil" } }
    when :ret then { t: "if", cond: json_expr(e[1]), then: { t: "return", value: json_expr(e[2]) }, else: { t: "nil" } }
    when :map then json_block({ t: "var", name: e[1] }, "map", [], e[2], json_expr(e[3]))
    when :each then json_block({ t: "var", name: e[1] }, "each", [], e[2], json_seq(e[3]))
    when :times
      recv = { t: "binop", op: "%", lhs: json_expr(e[1]), rhs: json_expr([:int, 4]) }
      json_block(recv, "times", [], e[2], json_seq(e[3]))
    # 段階11
    when :reach
      m4 = ->(x) { { t: "binop", op: "%", lhs: json_expr(x), rhs: json_expr([:int, 4]) } }
      json_block({ t: "range", lo: m4.(e[1]), hi: m4.(e[2]), excl: e[3] }, "each", [], e[4], json_seq(e[5]))
    when :incl
      json_send({ t: "range", lo: json_expr([:int, e[1]]), hi: json_expr([:int, e[2]]), excl: e[3] }, "include?", [json_expr(e[4])])
    when :bcall then json_block({ t: "var", name: e[1] }, e[2], e[3].map { json_expr(_1) }, e[4], json_seq(e[5]))
    # 段階10
    when :and then { t: "and", lhs: json_expr(e[1]), rhs: json_expr(e[2]) }
    when :or then { t: "or", lhs: json_expr(e[1]), rhs: json_expr(e[2]) }
    when :not then { t: "not", arg: json_expr(e[1]) }
    when :case
      pat = ->(p) { p.is_a?(Array) ? { t: "range", lo: p[0].to_s, hi: p[1].to_s, excl: p[2] } : { t: "int", v: p.to_s } }
      { t: "case", subject: json_expr(e[1]), arms: e[2].map { |ps| ps.map(&pat) },
        bodies: e[3].map { json_expr(_1) } + [json_expr(e[4])] }
    # 段階15
    when :dowhile
      cnt = [:var, e[1]]
      cond = e[2] ? { t: "not", arg: json_expr([:bin, "<=", cnt, [:int, 0]]) } : json_expr([:bin, ">", cnt, [:int, 0]])
      { t: "do_while", body: json_seq([[:opassign, e[1], "-", [:int, 1]], *e[3]]), cond: }
    when :opassign
      { t: "assign", name: e[1], value: { t: "binop", op: e[2], lhs: { t: "var", name: e[1] }, rhs: json_expr(e[3]) } }
    # 段階13: Proc（とらえる変数 captures と cvar / cassign は json_program の cellify が埋める）
    when :proc then { t: "proc", lambda: e[1], params: e[2], captures: [], body: json_seq(e[3]) }
    when :pcall then json_send({ t: "var", name: e[1] }, "call", e[2].map { json_expr(_1) })
    when :bpcall
      { t: "call_proc", name: e[1], args: e[2].map { json_expr(_1) },
        block: { t: "proc", lambda: false, params: [e[3]], captures: [], body: json_seq(e[4]) } }
    when :ppass then { t: "call_proc", name: e[1], args: e[2].map { json_expr(_1) }, block: { t: "var", name: e[3] } }
    # 段階17: Hash（キーは `% 5`）
    when :hlit
      m5 = ->(x) { { t: "binop", op: "%", lhs: json_expr(x), rhs: json_expr([:int, 5]) } }
      if e[2] then { t: "hash", elems: [json_expr(e[2])] }
      else { t: "hash", elems: [{ t: "nil" }] + e[1].flat_map { |k, v| [m5.(k), json_expr(v)] } }
      end
    when :hfetch
      json_send({ t: "var", name: e[1] }, "fetch",
                [{ t: "binop", op: "%", lhs: json_expr(e[2]), rhs: json_expr([:int, 5]) }, json_expr(e[3])])
    when :hsize then json_send({ t: "var", name: e[1] }, "size", [])
    when :hset
      json_send({ t: "var", name: e[1] }, "[]=",
                [{ t: "binop", op: "%", lhs: json_expr(e[2]), rhs: json_expr([:int, 5]) }, json_expr(e[3])])
    when :hdel
      json_send({ t: "var", name: e[1] }, "delete", [{ t: "binop", op: "%", lhs: json_expr(e[2]), rhs: json_expr([:int, 5]) }])
    when :heach
      { t: "send_block", recv: { t: "var", name: e[1] }, name: "each", args: [], params: [e[2], e[3]], locals: [e[2], e[3]],
        body: json_seq(e[4]) }
    # 段階38
    when :sym then { t: "sym", v: e[1] }
    when :const then { t: "const", name: e[1] }
    when :const_set then { t: "const_set", name: e[1], value: json_expr(e[2]) }
    when :masgn then { t: "masgn", targets: e[1].map { { t: "var", name: _1 } }, values: e[2].map { json_expr(_1) } }
    when :symcase
      { t: "case", subject: json_expr(e[1]), arms: e[2].map { |ps, _| ps.map { { t: "sym", v: _1 } } },
        bodies: e[2].map { |_, b| json_expr(b) } + [json_expr(e[3])] }
    when :shlit then { t: "hash", elems: [{ t: "nil" }] + e[1].flat_map { |k, v| [{ t: "sym", v: k }, json_expr(v)] } }
    when :sfetch then json_send({ t: "var", name: e[1] }, "fetch", [json_expr(e[2]), json_expr(e[3])])
    # 段階39
    when :isa then { t: "is_a", recv: json_expr(e[1]), class: e[2] }
    when :resmod then { t: "rescue", body: json_expr(e[1]), arms: [{ classes: [], var: nil }], handlers: [json_expr(e[2])] }
    when :exmsg then json_send({ t: "var", name: e[1] }, "message", [])
    when :raiseif
      r = e[2] ? { t: "raise_c", class: e[2], msg: json_expr(e[3]) } : { t: "raise_v", value: json_expr(e[3]) }
      { t: "if", cond: json_expr(e[1]), then: r, else: { t: "nil" } }
    when :begres
      b = json_rescue(json_seq(e[1]), e[2])
      e[3] ? { t: "ensure", body: b, ensure: json_seq(e[3]) } : b
    # 段階35
    when :str then { t: "str", v: e[1] }
    when :sbin then { t: "binop", op: e[1], lhs: json_expr(e[2]), rhs: json_expr(e[3]) }
    when :msend then json_send(json_expr(e[2]), e[3], e[4].map { json_expr(_1) })
    when :bloop then json_block(json_expr(e[1]), e[2], e[3].map { json_expr(_1) }, e[4], json_seq(e[5]))
    # 段階18
    when :enum
      recv = { t: "var", name: e[2] }
      blk = ->(name) { { t: "send_block", recv:, name:, args: [], params: e[3], locals: e[3], body: json_expr(e[4]) } }
      case e[1]
      when "sum" then json_send(recv, "sum", [])
      when "bsum", "hsum" then blk.("sum")
      when "selsum" then json_send(blk.("select"), "sum", [])
      when "rejsum" then json_send(blk.("reject"), "sum", [])
      when "hmapsum" then json_send(blk.("map"), "sum", [])
      when "hselsize" then json_send(blk.("select"), "size", [])
      # 段階19
      when "count", "min", "max" then json_send(recv, e[1], [])
      when "bcount", "hcount" then blk.("count")
      when "sort0" then json_send(json_send(recv, "sort", []), "[]", [json_expr([:int, 0])])
      when "inj" then blk.("inject")
      when "inj1" then { t: "send_block", recv:, name: "inject", args: [json_expr([:int, 1])], params: e[3], locals: e[3],
                         body: json_expr(e[4]) }
      # 段階20
      when "ewi" then json_send(blk.("each_with_index"), "size", [])
      end
    end
  end

  # 段階13: harness/ast.rb の「Proc にとらえられる変数」の解析と同じことを、1つのスコープ（トップレベルかメソッドの本体）の JSON にする。
  # Proc の本体が参照する外の変数（Proc の引数以外。名前はすべて重ならないように作っている）を、出てきた順にその Proc の captures にし、
  # スコープの中のその変数の読み書きをすべて cvar / cassign にする
  def cellify(nodes)
    cells = []
    collect = lambda do |x, bound|
      case x
      when Array then x.each { collect.(_1, bound) }
      when Hash
        if x["t"] == "proc"
          inner = bound + x["params"]
          names = []
          walk_names(x["body"]) { |n| names << n unless inner.include?(n) }
          x["captures"] = names.uniq
          cells.concat(names)
        end
        x.each_value { collect.(_1, bound) }
      end
    end
    collect.(nodes, [])
    cells = cells.uniq
    return nodes if cells.empty?

    rename = lambda do |x|
      case x
      when Array then x.each { rename.(_1) }
      when Hash
        x["t"] = "cvar" if x["t"] == "var" && cells.include?(x["name"])
        x["t"] = "cassign" if x["t"] == "assign" && cells.include?(x["name"])
        x.each_value { rename.(_1) }
      end
    end
    rename.(nodes)
    nodes
  end

  def walk_names(x, &blk)
    case x
    when Array then x.each { walk_names(_1, &blk) }
    when Hash
      blk.call(x["name"]) if %w[var assign cvar cassign].include?(x["t"])
      x.each_value { walk_names(_1, &blk) }
    end
  end

  def json_send(recv, name, args) = { t: "send", recv:, name:, args: }

  # 段階39: rescue の節（[[クラス...], 変数 or nil, [文...]]...）
  def json_rescue(body, arms)
    { t: "rescue", body:, arms: arms.map { |cs, ex, _| { classes: cs, var: ex ? { t: "var", name: ex } : nil } },
      handlers: arms.map { |_, _, hs| json_seq(hs) } }
  end

  # ブロックの中で代入するのは外の変数だけなので、ブロックの中だけの変数は引数だけ
  def json_block(recv, name, args, param, body)
    { t: "send_block", recv:, name:, args:, params: [param], locals: [param], body: }
  end

  def json_seq(stmts)
    stmts[0..-2].reverse.reduce(json_expr(stmts.last)) { |acc, s| { t: "seq", first: json_expr(s), second: acc } }
  end

  def json_program(prog)
    jp = ->(x) { JSON.parse(JSON.generate(x)) }
    defs = prog[:methods].map do |m|
      b = json_seq(m[:body])
      b = json_rescue(b, [m[:rescue]]) if m[:rescue] # 段階39
      d = { t: "def", name: m[:name], params: m[:params], body: cellify(jp.(b)) }
      d[:block] = "b" if m[:blk]
      d[:defaults] = m[:defaults].map { json_expr(_1) } if m[:defaults] # 段階39
      d
    end
    if (k = prog[:klass])
      members = k[:methods].map { |m| { t: "def", name: m[:name], params: m[:params], body: json_seq(m[:body]) } }
      defs << { t: "class", name: k[:name], members: }
    end
    jp.(defs + cellify(jp.(prog[:stmts].map { { t: "expr", e: json_expr(_1) } })))
  end

  # ---- 実行 ----

  def execute(prog, dir, name)
    src = File.join(dir, "#{name}.rb")
    File.write(src, render(prog))
    parsed =
      begin
        JSON.parse(JSON.generate(SpinelAst.program(File.read(src), src)))
      rescue SpinelAst::Unsupported
        # 縮小の途中で、呼び出しを残したままメソッドの定義を消した候補などは読めない。分類を変えたものとして捨てる
        nil
      end
    if parsed.nil? || parsed != json_program(prog)
      bad = Result.new(stdout: "", status: -1, exc: "HarnessMismatch")
      return [{ cruby: bad, spinel: bad, lean_cruby: bad, lean_spinel: bad }, verdict(:finding, "harness", "reparse"), src]
    end
    json = JSON.generate(parsed)
    r = {
      cruby: run_cruby(src, timeout: TIMEOUT),
      spinel: run_spinel(src, dir, timeout: TIMEOUT),
      lean_cruby: run_lean(json, "cruby", timeout: TIMEOUT),
      lean_spinel: run_lean(json, "spinel", timeout: TIMEOUT),
    }
    v = classify(r)
    v = explain_known_bug(prog, r[:spinel]) || v if v.kind == :finding && r[:spinel].to_h != r[:lean_spinel].to_h
    v = order_like(r) || v if v.kind == :finding
    v = explain_compile_error(prog, dir, name) || v if v.name == "spinel-compile-error"
    [r, v, src]
  end

  def parallel_map(items, jobs)
    q = Queue.new
    items.each_with_index { q << [_1, _2] }
    q.close
    out = Array.new(items.size)
    Array.new([jobs, items.size].min) do
      Thread.new { while (it = q.pop) do out[it[1]] = yield(it[0], it[1]) end }
    end.each(&:join)
    out
  end

  # ---- 縮小 ----

  def deep(x) = Marshal.load(Marshal.dump(x))

  # 式の型（:int / :bool）。ローカル変数は代入の右辺から、引数は Integer。
  def type_of(e, env, rets)
    case e[0]
    when :int then :int
    when :neg, :p then type_of(e[1], env, rets)
    when :float then :float
    when :send0 then e[1] == "to_f" || (e[1].include?("(") && !e[1].include?("(-")) ? :float : :int
    when :true, :false, :block_given then :bool
    when :var then env[e[1]]
    when :bin
      if CMP.include?(e[1]) then :bool
      elsif [e[2], e[3]].any? { type_of(_1, env, rets) == :float } then :float
      else :int
      end
    when :if then type_of(e[2], env, rets)
    when :call then rets[e[1]]
    when :size, :index, :yield, :bcall, :kcall, :case, :pcall then :int
    when :bpcall, :ppass then rets[e[1]]
    when :proc then :proc
    when :and, :or then type_of(e[1], env, rets)
    when :not, :incl then :bool
    when :arr, :map then :arr
    when :hlit then :hash
    when :hfetch, :hsize, :enum then :int
    when :str, :sbin then :str
    when :msend then e[1]
    end
  end

  # プログラム中のすべての式の位置（[取り出し, 置き換え, 型]）
  def expr_slots(prog)
    rets = prog[:methods].to_h { [_1[:name], _1[:ret]] }
    slots = []
    stmt_walk = nil
    walk = lambda do |get, set, env|
      e = get.call
      slots << [get, set, type_of(e, env, rets)]
      case e[0]
      when :bin then (2..3).each { |i| walk.(-> { get.call[i] }, ->(v) { get.call[i] = v }, env) }
      when :neg, :p then walk.(-> { get.call[1] }, ->(v) { get.call[1] = v }, env)
      when :if then (1..3).each { |i| walk.(-> { get.call[i] }, ->(v) { get.call[i] = v }, env) }
      when :call
        e[2].each_index { |i| walk.(-> { get.call[2][i] }, ->(v) { get.call[2][i] = v }, env) }
      when :index then walk.(-> { get.call[2] }, ->(v) { get.call[2] = v }, env)
      when :yield then walk.(-> { get.call[1] }, ->(v) { get.call[1] = v }, env)
      when :send0 then walk.(-> { get.call[2] }, ->(v) { get.call[2] = v }, env)
      when :arr then e[1].each_index { |i| walk.(-> { get.call[1][i] }, ->(v) { get.call[1][i] = v }, env) }
      when :bcall
        e[3].each_index { |i| walk.(-> { get.call[3][i] }, ->(v) { get.call[3][i] = v }, env) }
        stmt_walk.(e[5], env.merge(e[4] => :int))
      when :kcall
        e[3].each_index { |i| walk.(-> { get.call[3][i] }, ->(v) { get.call[3][i] = v }, env) }
      when :and, :or then (1..2).each { |i| walk.(-> { get.call[i] }, ->(v) { get.call[i] = v }, env) }
      when :not then walk.(-> { get.call[1] }, ->(v) { get.call[1] = v }, env)
      when :incl then walk.(-> { get.call[4] }, ->(v) { get.call[4] = v }, env)
      when :hlit # 段階17
        e[1].each_index { |i| (0..1).each { |j| walk.(-> { get.call[1][i][j] }, ->(v) { get.call[1][i][j] = v }, env) } }
        walk.(-> { get.call[2] }, ->(v) { get.call[2] = v }, env) if e[2]
      when :hfetch then (2..3).each { |i| walk.(-> { get.call[i] }, ->(v) { get.call[i] = v }, env) }
      when :sbin then (2..3).each { |i| walk.(-> { get.call[i] }, ->(v) { get.call[i] = v }, env) } # 段階35
      when :msend
        walk.(-> { get.call[2] }, ->(v) { get.call[2] = v }, env)
        e[4].each_index { |i| walk.(-> { get.call[4][i] }, ->(v) { get.call[4][i] = v }, env) }
      when :enum then walk.(-> { get.call[4] }, ->(v) { get.call[4] = v }, env.merge(e[3].to_h { [_1, :int] })) if e[4] # 段階18
      when :pcall, :bpcall, :ppass # 段階13
        e[2].each_index { |i| walk.(-> { get.call[2][i] }, ->(v) { get.call[2][i] = v }, env) }
        stmt_walk.(e[4], env.merge(e[3] => :int)) if e[0] == :bpcall
      when :proc then stmt_walk.(e[3], env.merge(e[2].to_h { [_1, :int] }))
      when :case
        walk.(-> { get.call[1] }, ->(v) { get.call[1] = v }, env)
        e[3].each_index { |i| walk.(-> { get.call[3][i] }, ->(v) { get.call[3][i] = v }, env) }
        walk.(-> { get.call[4] }, ->(v) { get.call[4] = v }, env)
      end
    end
    stmt_walk = lambda do |stmts, env|
      stmts.each_index do |i|
        s = stmts[i]
        case s[0]
        when :assign
          walk.(-> { stmts[i][2] }, ->(v) { stmts[i][2] = v }, env)
          env[s[1]] = type_of(s[2], env, rets)
        when :puts then walk.(-> { stmts[i][1] }, ->(v) { stmts[i][1] = v }, env)
        when :ifputs then (1..2).each { |j| walk.(-> { stmts[i][j] }, ->(v) { stmts[i][j] = v }, env) }
        when :push then walk.(-> { stmts[i][2] }, ->(v) { stmts[i][2] = v }, env)
        when :each, :times
          walk.(-> { stmts[i][1] }, ->(v) { stmts[i][1] = v }, env) if s[0] == :times
          stmt_walk.(s[3], env.merge(s[2] => :int))
        when :opassign then walk.(-> { stmts[i][3] }, ->(v) { stmts[i][3] = v }, env)
        when :reach
          (1..2).each { |j| walk.(-> { stmts[i][j] }, ->(v) { stmts[i][j] = v }, env) }
          stmt_walk.(s[5], env.merge(s[4] => :int))
        when :dowhile then stmt_walk.(s[3], env.merge(s[1] => :int))
        when :bloop # 段階35
          walk.(-> { stmts[i][1] }, ->(v) { stmts[i][1] = v }, env)
          s[3].each_index { |j| walk.(-> { stmts[i][3][j] }, ->(v) { stmts[i][3][j] = v }, env) }
          stmt_walk.(s[5], env.merge(s[4] => s[2] == "each_char" ? :str : (s[2] == "each_slice" ? :arr : :int)))
        when :hset then (2..3).each { |j| walk.(-> { stmts[i][j] }, ->(v) { stmts[i][j] = v }, env) }
        when :hdel then walk.(-> { stmts[i][2] }, ->(v) { stmts[i][2] = v }, env)
        when :heach then stmt_walk.(s[4], env.merge(s[2] => :int, s[3] => :int))
        when :jump
          walk.(-> { stmts[i][2] }, ->(v) { stmts[i][2] = v }, env)
          walk.(-> { stmts[i][3] }, ->(v) { stmts[i][3] = v }, env) if s[3]
        when :ret then (1..2).each { |j| walk.(-> { stmts[i][j] }, ->(v) { stmts[i][j] = v }, env) }
        else walk.(-> { stmts[i] }, ->(v) { stmts[i] = v }, env)
        end
      end
    end
    prog[:methods].each { |m| stmt_walk.(m[:body], m[:params].to_h { [_1, :int] }.merge(m[:blk] ? { "b" => :proc } : {})) }
    prog[:klass]&.dig(:methods)&.each { |m| stmt_walk.(m[:body], m[:params].to_h { [_1, :int] }) }
    stmt_walk.(prog[:stmts], {})
    slots
  end

  def literal_shrinks(n)
    [0, 1, -1, n / 2, n - (n <=> 0)].uniq.reject { _1 == n || _1.abs > n.abs }
  end

  # 1手だけ小さくしたプログラムの候補を、小さくなる順に列挙する
  def shrink_candidates(prog)
    cands = []
    if prog[:stmts].size > 1
      prog[:stmts].each_index { |i| cands << deep(prog).tap { _1[:stmts].delete_at(i) } }
    end
    prog[:methods].each_index do |j|
      cands << deep(prog).tap { _1[:methods].delete_at(j) }
      (prog[:methods][j][:body].size - 1).times { |i| cands << deep(prog).tap { _1[:methods][j][:body].delete_at(i) } }
    end
    expr_slots(prog).each_with_index do |(get, _, ty), k|
      e = get.call
      repl = []
      case e[0]
      when :bin then repl.concat([e[2], e[3]]) if ty == :int
      when :neg, :p then repl << e[1]
      when :if then repl.concat([e[2], e[3]])
      when :call then repl.concat(e[2]) if ty == :int
      when :and, :or then repl.concat([e[1], e[2]])
      when :case then repl.concat(e[3] + [e[4]])
      when :int then repl.concat(literal_shrinks(e[1]).map { [:int, _1] })
      when :sbin then repl << e[2] # 段階35: String の式は左の String に
      when :msend then repl << e[2] if ty == :str && type_of(e[2], {}, {}) == :str
      when :str then repl << [:str, ""] unless e[1].empty?
      end
      if e[0] != :int && e[0] != :true && e[0] != :false && e[0] != :float && %i[int float bool].include?(ty)
        repl.concat(case ty
                    when :int then [[:int, 0], [:int, 1]]
                    when :float then [[:float, 0.0], [:float, 1.0]]
                    else [[:true], [:false]]
                    end)
      end
      repl.each do |r|
        c = deep(prog)
        expr_slots(c)[k][1].call(deep(r))
        cands << c
      end
    end
    cands
  end

  def shrink(prog, class_key, dir, jobs, budget: 400)
    FileUtils.mkdir_p(dir)
    seen = {}
    tries = 0
    loop do
      cands = shrink_candidates(prog).reject { seen.key?(render(_1)) }
      accepted = nil
      cands.each_slice(jobs) do |batch|
        break if tries >= budget

        tries += batch.size
        ok = parallel_map(batch, jobs) do |c, i|
          seen[render(c)] = true
          _, v, = execute(c, dir, "shrink-#{i}")
          v.class_key == class_key
        end
        idx = ok.index(true)
        if idx
          accepted = batch[idx]
          break
        end
      end
      break unless accepted

      prog = accepted
    end
    [prog, tries]
  end

  def describe(r)
    { "cruby" => r[:cruby], "spinel" => r[:spinel], "lean(cruby)" => r[:lean_cruby], "lean(spinel)" => r[:lean_spinel] }
      .map { |k, v| format("%-13s: %s", k, v.show) }
  end
end

if $PROGRAM_NAME == __FILE__
  opts = { seed: 1, count: 50, jobs: 4, depth: 3, shrink: true, smoke: false, procs: nil, builtins: nil, l1: nil }
  OptionParser.new do |o|
    o.on("--seed S", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
    o.on("--jobs J", Integer) { opts[:jobs] = _1 }
    o.on("--depth D", Integer) { opts[:depth] = _1 }
    o.on("--no-shrink") { opts[:shrink] = false }
    o.on("--smoke") { opts[:smoke] = true }
    o.on("--procs") { opts[:procs] = true } # 段階13: すべてのプログラムで Proc を作る
    o.on("--builtins") { opts[:builtins] = true } # 段階35: すべてのプログラムに段階34 の組み込みメソッドの文を足す
    o.on("--l1") { opts[:l1] = true } # 段階38・39: すべてのプログラムに L1 の文（Symbol・定数・多重代入、既定引数・is_a?・raise・rescue・ensure）を足す
    o.on("--only I,J", Array) { opts[:only] = _1.map(&:to_i) } # 指定した番号だけ実行する
    o.on("--replay S:I") { opts[:replay] = _1.split(":").map(&:to_i) }
  end.parse!

  program_seed = ->(seed, i) { seed * 1_000_003 + i }

  if opts[:replay]
    seed, i = opts[:replay]
    dir = File.join(ROOT, "build", "fuzz", "replay")
    FileUtils.mkdir_p(dir)
    prog = Fuzz.generate(program_seed.(seed, i), max_depth: opts[:depth], procs: opts[:procs], builtins: opts[:builtins], l1: opts[:l1])
    r, v, src = Fuzz.execute(prog, dir, "case-#{seed}-#{i}")
    puts File.read(src)
    puts "#{v.name} (#{v.category}) #{v.detail}"
    puts Fuzz.describe(r)
    exit 0
  end

  dir = File.join(ROOT, "build", "fuzz", "seed-#{opts[:seed]}#{opts[:procs] ? '-procs' : ''}#{opts[:builtins] ? '-builtins' : ''}#{opts[:l1] ? '-l1' : ''}")
  findings_dir = File.join(ROOT, "build", "fuzz", "findings")
  FileUtils.mkdir_p([dir, findings_dir])
  indices = opts[:only] || (0...opts[:count]).to_a
  progs = indices.map { Fuzz.generate(program_seed.(opts[:seed], _1), max_depth: opts[:depth], procs: opts[:procs], builtins: opts[:builtins], l1: opts[:l1]) }
  results = Fuzz.parallel_map(progs, opts[:jobs]) { |p, k| Fuzz.execute(p, dir, format("case-%04d", indices[k])) }

  counts = Hash.new(0)
  shrunk = {}
  results.each_with_index do |(r, v, src), k|
    i = indices[k]
    counts[v.name] += 1
    if v.kind == :known && v.name != "spinel-int64-overflow"
      puts format("%-21s %s:%d  %s", "known", opts[:seed], i, "#{v.name}  #{src.delete_prefix("#{ROOT}/")}")
    end
    next if %i[ok known].include?(v.kind)

    puts format("%-21s %s:%d  %s  %s", v.name.upcase, opts[:seed], i, v.detail, src.delete_prefix("#{ROOT}/"))
    Fuzz.describe(r).each { puts "    #{_1}" }
    next unless opts[:shrink] && v.kind == :finding && !shrunk.key?(v.class_key)

    small, tries = Fuzz.shrink(progs[k], v.class_key, File.join(ROOT, "build", "fuzz", "shrink"), opts[:jobs])
    sr, = Fuzz.execute(small, File.join(ROOT, "build", "fuzz", "shrink"), "final")
    out = File.join(findings_dir, "#{v.name}-#{opts[:seed]}-#{i}.rb")
    header = ["# fuzz: #{v.name} (#{v.category})", "# seed #{opts[:seed]}:#{i}, #{tries} 回の試行で縮小", *Fuzz.describe(sr).map { "#   #{_1}" }]
    File.write(out, header.join("\n") + "\n" + Fuzz.render(small))
    shrunk[v.class_key] = out
    puts "    shrunk (#{tries} tries) -> #{out.delete_prefix("#{ROOT}/")}"
    Fuzz.render(small).each_line { puts "      | #{_1}" }
  end

  kinds = results.map { _2.kind }.tally
  detail = counts.sort.map { "#{_2} #{_1}" }.join(", ")
  puts "fuzz: #{progs.size} programs (seed #{opts[:seed]}, depth #{opts[:depth]}) | " \
       "#{kinds.fetch(:ok, 0)} agree, #{kinds.fetch(:known, 0)} known, #{kinds.fetch(:finding, 0)} finding, " \
       "#{kinds.fetch(:inconclusive, 0)} inconclusive | #{detail}"
  exit(opts[:smoke] && (kinds.key?(:finding) || kinds.key?(:inconclusive)) ? 1 : 0)
end
