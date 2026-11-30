# frozen_string_literal: true

# 差分テスト用のランダムなプログラム生成器（サブセットの中だけ）。
#
# 生成するのは docs/decisions/2026-11-29-minimal-subset.md のサブセットのうち、
# Spinel の静的型推論でも型が付くように「型ごとに」組み立てたプログラム:
#
# - 値の型は Integer と真偽値の2つ（ローカル変数・引数・戻り値の型は1つに決まる）
# - メソッドは先に定義したものだけを呼べる（相互再帰はしない）
# - 再帰するメソッドは第1引数 p0 で停止を保証する:
#     if p0 <= 0 then 基底 else ...m(p0 - 1, ...)... end   （自分の呼び出しは2回まで）
#   外から呼ぶときの第1引数は `(e % 5)` にして、深さを 0..4 に抑える
# - Integer リテラルは int64 に収める（Spinel の Bignum リテラルは意味論の対象外なので作らない）
#
# プログラムは小さな AST（配列）で持ち、shrink もこの AST の上で行う。
# Ruby ソースへの変換は `render`。全部の部分式を括弧で囲み、優先順位に頼らない。

module Fuzz
  INT64_MAX = 2**63 - 1
  INT64_MIN = -2**63
  ARITH = %w[+ - * / %].freeze
  CMP = %w[< <= > >= == !=].freeze
  REC_MOD = 5

  BOUNDARY = [
    INT64_MAX, INT64_MIN, INT64_MAX - 1, INT64_MIN + 1,
    2**31, 2**31 - 1, -2**31, 2**32, 2**62, -2**62, 2**62 - 1,
    3_037_000_499, 3_037_000_500, -3_037_000_500, # √(2**63) の前後
  ].freeze

  # AST のノード（すべて配列。先頭が種類）
  #   [:int, n] [:true] [:false] [:nil] [:var, name]
  #   [:bin, op, a, b] [:neg, a] [:if, c, t, e] [:call, name, [args]]
  #   [:assign, name, e]                      … 文（メソッド本体とトップレベル）
  #   [:puts, e] [:ifputs, c, e]               … トップレベルの文
  # メソッド: { name:, params: [..], ret: :int|:bool, rec:, body: [文..., 式] }
  # プログラム: { methods: [...], stmts: [...] }

  class Gen
    def initialize(rng, max_depth: 3)
      @rng = rng
      @max_depth = max_depth
    end

    def program
      methods = []
      @rng.rand(0..3).times { |i| methods << gen_method("m#{i}", methods) }
      scope = {}
      stmts = Array.new(@rng.rand(1..5)) { top_stmt(methods, scope) }
      stmts << [:puts, expr(:int, @max_depth, { methods:, scope: })] unless stmts.any? { _1[0] != :assign }
      { methods:, stmts: }
    end

    private

    def chance(p) = @rng.rand < p

    def pick(xs) = xs[@rng.rand(xs.size)]

    def literal
      r = @rng.rand
      if r < 0.6 then @rng.rand(-5..20)
      elsif r < 0.8 then pick(BOUNDARY)
      else
        bits = @rng.rand(1..63)
        n = @rng.rand(0...(2**bits))
        chance(0.5) ? -n : n
      end
    end

    def gen_method(name, callees)
      ret = chance(0.75) ? :int : :bool
      rec = chance(0.4)
      nparams = @rng.rand(1..3)
      params = Array.new(nparams) { "p#{_1}" }
      scope = params.to_h { [_1, :int] }
      me = { name:, params:, ret:, rec: }
      ctx = { methods: callees, scope: }
      body = []
      @rng.rand(0..2).times do |i|
        t = chance(0.8) ? :int : :bool
        body << [:assign, "v#{i}", expr(t, @max_depth - 1, ctx)]
        scope["v#{i}"] = t
      end
      if rec
        @self_budget = 2
        step = expr(ret, @max_depth, ctx.merge(self: me))
        @self_budget = 0
        base = expr(ret, @max_depth - 1, ctx)
        body << [:if, [:bin, "<=", [:var, "p0"], [:int, 0]], base, step]
      else
        body << expr(ret, @max_depth, ctx)
      end
      me.merge(body:)
    end

    def top_stmt(methods, scope)
      ctx = { methods:, scope: }
      r = @rng.rand
      if r < 0.3
        t = chance(0.8) ? :int : :bool
        name = "x#{scope.size}"
        e = expr(t, @max_depth, ctx)
        scope[name] = t
        [:assign, name, e]
      elsif r < 0.85
        [:puts, expr(chance(0.8) ? :int : :bool, @max_depth, ctx)]
      else
        [:ifputs, expr(:bool, @max_depth - 1, ctx), expr(:int, @max_depth - 1, ctx)]
      end
    end

    def vars(ctx, t) = ctx[:scope].select { |_, ty| ty == t }.keys

    def expr(t, depth, ctx)
      return leaf(t, ctx) if depth <= 0 || chance(0.2)

      t == :int ? int_expr(depth, ctx) : bool_expr(depth, ctx)
    end

    def leaf(t, ctx)
      vs = vars(ctx, t)
      return [:var, pick(vs)] if !vs.empty? && chance(0.6)
      return [:int, literal] if t == :int

      chance(0.5) ? [:true] : [:false]
    end

    def int_expr(depth, ctx)
      d = depth - 1
      case @rng.rand
      when 0...0.5 then [:bin, pick(ARITH), expr(:int, d, ctx), expr(:int, d, ctx)]
      when 0.5...0.6 then [:neg, expr(:int, d, ctx)]
      when 0.6...0.75 then [:if, expr(:bool, d, ctx), expr(:int, d, ctx), expr(:int, d, ctx)]
      else call_expr(:int, d, ctx) || leaf(:int, ctx)
      end
    end

    def bool_expr(depth, ctx)
      d = depth - 1
      case @rng.rand
      when 0...0.55 then [:bin, pick(CMP), expr(:int, d, ctx), expr(:int, d, ctx)]
      when 0.55...0.65 then [:bin, pick(%w[== !=]), expr(:bool, d, ctx), expr(:bool, d, ctx)]
      when 0.65...0.8 then [:if, expr(:bool, d, ctx), expr(:bool, d, ctx), expr(:bool, d, ctx)]
      else call_expr(:bool, d, ctx) || leaf(:bool, ctx)
      end
    end

    def call_expr(t, d, ctx)
      me = ctx[:self]
      cands = ctx[:methods].select { _1[:ret] == t }
      use_self = me && me[:ret] == t && @self_budget.positive? && chance(0.6)
      if use_self
        @self_budget -= 1
        rest = me[:params].drop(1).map { expr(:int, d, ctx) }
        return [:call, me[:name], [[:bin, "-", [:var, "p0"], [:int, 1]], *rest]]
      end
      return nil if cands.empty?

      m = pick(cands)
      args = m[:params].each_with_index.map do |_, i|
        a = expr(:int, d, ctx)
        m[:rec] && i.zero? ? [:bin, "%", a, [:int, REC_MOD]] : a
      end
      [:call, m[:name], args]
    end
  end

  module_function

  def render_expr(e)
    case e[0]
    when :int then e[1].to_s
    when :true then "true"
    when :false then "false"
    when :nil then "nil"
    when :var then e[1]
    when :bin then "(#{render_expr(e[2])} #{e[1]} #{render_expr(e[3])})"
    when :neg then "-(#{render_expr(e[1])})"
    when :if then "(if #{render_expr(e[1])} then #{render_expr(e[2])} else #{render_expr(e[3])} end)"
    when :call then "#{e[1]}(#{e[2].map { render_expr(_1) }.join(', ')})"
    else raise ArgumentError, "not an expression: #{e.inspect}"
    end
  end

  def render_stmt(s, indent = "")
    case s[0]
    when :assign then "#{indent}#{s[1]} = #{render_expr(s[2])}"
    when :puts then "#{indent}puts(#{render_expr(s[1])})"
    when :ifputs then "#{indent}if #{render_expr(s[1])}\n#{indent}  puts(#{render_expr(s[2])})\n#{indent}end"
    else "#{indent}#{render_expr(s)}"
    end
  end

  def render(prog)
    defs = prog[:methods].map do |m|
      body = m[:body].map { render_stmt(_1, "  ") }.join("\n")
      "def #{m[:name]}(#{m[:params].join(', ')})\n#{body}\nend\n"
    end
    (defs + [prog[:stmts].map { render_stmt(_1) }.join("\n") + "\n"]).join("\n")
  end

  def generate(seed, max_depth: 3)
    Gen.new(Random.new(seed), max_depth:).program
  end
end
