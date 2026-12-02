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
# 段階4・5（docs/decisions/2026-11-30-yield.md）で、配列とブロックも作る:
#
# - 整数の配列（リテラル・`push`・`size`・`a[(e % n)]`。n は作ったときの長さで、配列は縮まないので範囲内）
# - ブロックつきの組み込みメソッド（`a.each do |x| ... end`・`(e % 4).times do |i| ... end`・`a.map { |x| e }`）。
#   ブロックの本体は、外の Integer の変数への代入と puts だけ（ブロックの中だけの変数は作らない）
# - yield を使うクラス `K`（引数1つのメソッドが、本体の中で `yield(e)` の値を使う）と、
#   ブロックを渡す呼び出し `k.y0(e) { |y| 代入...; 式 }`。再帰はしない（Spinel がコンパイルしないため）。
#   呼び出しは文の直下（代入の右辺か puts の引数）にだけ置き、外の変数の読み書きの順番に頼らない
#
# 段階7（docs/decisions/2026-11-30-block-control.md）で、ブロックの制御も作る:
#
# - each・times のブロックの本体に `next if c` / `break if c`（値なし）
# - クラス K のメソッドに渡すブロックの本体に `next (e) if c` / `break (e) if c`（値は Integer。呼び出しの値も Integer のまま）
# - クラス K のメソッドの中の `(if block_given? then yield(e) else e2 end)` と、ブロックなしの呼び出し `k.yN(e)`
#   （block_given? で守っていない yield に当たれば LocalJumpError。例外クラスも比べる）
#
# 段階6（docs/decisions/2026-11-30-float.md）で、Float も作る（プログラムの半分弱）:
#
# - 型 :float（リテラル・Float の変数・四則演算・単項マイナス・if・`(e).to_f`。四則演算の片方は Integer でもよい）
# - 比較（Float 同士と、Float と Integer）
# - Integer への変換 `(f).to_i` などは、NaN・無限大・int64 の外で CRuby と Spinel が分かれるので、
#   `(if f < 1.0e15 then (if f > -1.0e15 then (f).round else 0 end) else 0 end)` の形でだけ作る
# - 段階9 で Float の `%`（右辺はリテラル）と `round(n)`（`[:send0, "round(3)", e]` の形）も作る。段階13 で `floor(n)`・`ceil(n)` も。メソッドの引数と戻り値は Integer と真偽値のまま
#
# 段階10（docs/decisions/2026-12-01-logic-case.md）で、`&&`・`||`・`!`・複合代入・`case/when` も作る:
#
# - 真偽値の式 `(b && b)`・`(b || b)`・`(!b)` と、Integer の式 `(i && i)`・`(i || i)`（Integer はいつも truthy）
# - Integer の式 `(case s when 1, 2 then e ... else e end)`（パターンは -2..5 の Integer のリテラル）
# - 文 `x op= e`（op は + - * / %。トップレベルと each・times のブロックの本体の、外の Integer の変数）
#
# 段階11（docs/decisions/2026-12-01-range-until.md）で、Range も作る:
#
# - `case/when` のパターンに範囲 `lo..hi`・`lo...hi`（両端は -2..5 の Integer のリテラル）
# - 真偽値の式 `((lo..hi).include?(e))`（両端は -3..6 の Integer のリテラル）
# - 文 `(((e) % 4)..((e) % 4)).each do |i| ... end`（両端が式の Range。`times` の文の一部をこの形にする）
#
# 段階13（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）で、Proc も作る（プログラムの約 1/3。有無は別の乱数で決めるので、
# Proc を作らないプログラムは段階12までと同じ）:
#
# - `q = proc { |r1, r2| 文...; 式 }` / `lambda { ... }`（引数 0〜2 個、値は Integer）。本体は外の Integer の変数への代入・複合代入と puts、
#   `next (e) if c`、lambda だけ `return (e) if c`。外の変数（Float の変数を含む）は参照でとらえるので、作った後の代入も見える
# - 呼び出し `q.call(e, ...)`（引数の数は合わせる）。外の変数を書き換えるか puts する Proc の呼び出しは、文の直下（代入の右辺か puts の引数）にだけ置く
# - `&b` を受け取るメソッド `def m(p0, &b)`（本体で `b.call(e)`、再帰は `m(p0 - 1, &b)`）と、ブロックを書いた呼び出し `m(e) { |y| ... }`・
#   `m(e, &q)`（どちらも文の直下）
# - メソッドの本体の中でも Proc を作って呼ぶ（引数とメソッドの変数をとらえる）
#
# 段階14（docs/decisions/2026-12-01-block-return.md）で、プログラムの最後に次を足す（足すかどうかは別の乱数で決め、
# 生成はそれまでの生成の後で行うので、足さないプログラムは段階13までと同じ）:
#
# - クラス K があれば、yield で呼ばれるブロックの中の return を使うメソッド
#   `def r0(p0) k = K.new; v0 = k.yN(e) { |y| return (e) if c; e }; e end` と、その呼び出し `puts(r0(e))`
# - `&b` を受け取る Integer のメソッドがあれば、ブロックの break を使う呼び出し `puts(m(e) { |y| break (e) if c; e })`
# - Integer の桁数つきの丸め `puts(((e) % 10^15).floor(-k))`（floor・ceil・round・truncate、k は 1〜18）
#
# 段階15（docs/decisions/2026-12-01-do-while-round15.md）で、段階14の後にさらに次を足す（3割くらい。足さないプログラムは段階14までと同じ）:
#
# - `w = ((e) % 4)` と `begin w -= 1; 文...; end while (w > 0)`（か `end until (w <= 0)`）。本体は each・times と同じ
#   （外の Integer の変数への代入・複合代入と puts、ときどき `next if c` / `break if c`）。数を減らす文を本体の先頭に置くので、
#   next でも必ず終わる。w が 0 でも本体は1回実行される
#
# 段階16（docs/decisions/2026-12-01-proc-return-home.md）で、段階15の後にさらに次を足す（3割くらい。足さないプログラムは段階15までと同じ）:
#
# - proc を受け取って呼ぶメソッド `def hN(f, x) v = f.call(x); (v + 1) end` と、proc の return を使うメソッド
#   `def rN(p0) q = proc { |y| return (e) if c; e }; v0 = q.call(e); v1 = hN(q, e); e end`、その呼び出し `puts(rN(e))`。
#   q の return は、q を作った rN の呼び出しから戻る（hN の中で呼んでも hN を通り抜ける）
#
# 段階17（docs/decisions/2026-12-01-hash.md）で、段階16の後にさらに次を足す（3割くらい。足さないプログラムは段階16までと同じ）:
#
# - Integer をキーと値にした Hash `hN = {((e) % 5) => (e), ...}`（ときどき `Hash.new(e)`）と、それを使う文を 2〜4 個:
#   `hN[((e) % 5)] = (e)`、`hN.delete(((e) % 5))`、`puts(hN.fetch(((e) % 5), (e)))`、`puts(hN.size)`、
#   `hN.each do |k, v| 文... end`（本体は each・times と同じで、k と v を読める）
#
# 段階18（docs/decisions/2026-12-01-map-select-sum.md）で、段階17の後にさらに次を足す（3割くらい）:
#
# - Integer の配列 `aN = [e, ...]` と Hash `hN = {((e) % 5) => (e), ...}` を作り、`puts` を 2〜4 個:
#   `aN.sum`・`aN.sum { |x| e }`・`aN.select { |x| c }.sum`・`aN.reject { |x| c }.sum`・
#   `hN.map { |k, v| e }.sum`・`hN.select { |k, v| c }.size`・`hN.sum { |k, v| e }`（ブロックは式1つ）
#
# 段階21（docs/decisions/2026-12-01-show-collections.md）で、段階18の文の後に3割くらい、配列をそのまま出す `puts(aN)` と、
# 配列と Hash を入れ子にした配列の `puts(([aN, [e], hN]).to_s)` を足す
#
# 段階35（docs/decisions/2026-12-02-block-builtins.md）で、段階34 の組み込みメソッドを使う文をプログラムの最後に足す
# （足すかどうかと中身は別の乱数で決めるので、足さないプログラムは段階34までと同じ。`--builtins` で全部のプログラムに足す）:
#
# - Integer の `(e).even?`・`odd?`・`zero?`・`abs`・`(((e) % 95) + 32).chr`（chr は印字できる ASCII だけ）
# - Integer の配列 `aN = [e, ...]` と `(aN << (e))`・`first`・`last`・`empty?`・`include?(e)`・`reverse`・`join`・`join(sep)`
# - String の式（リテラル・chr・`+`・`s * ((e) % 4)`・reverse・upcase・downcase）と `empty?`・`include?(s)`・`ord`・
#   `split`・`split(sep)`・`chars`（String の配列にも first・include?・reverse・join・length を続ける）
# - 段階35 のブロックつきのメソッド `((e) % 3).upto(uN) do |i| ... end`・`downto`（uN は新しい変数）・`sN.each_char do |c| ... end`・
#   `aN.each_slice(k) do |sl| ... end`。本体は外の Integer の変数への代入と puts、ときどき next・break

# プログラムは小さな AST（配列）で持ち、shrink もこの AST の上で行う。
# Ruby ソースへの変換は `render`。全部の部分式を括弧で囲み、優先順位に頼らない。

module Fuzz
  INT64_MAX = 2**63 - 1
  INT64_MIN = -2**63
  ARITH = %w[+ - * / %].freeze
  CMP = %w[< <= > >= == !=].freeze
  REC_MOD = 5
  FARITH = %w[+ - * /].freeze
  FTOI = %w[to_i floor ceil round].freeze
  FMOD_DIVISORS = [360.0, 2.5, -3.0, 1.5, 1e10, -7.25, 1.0].freeze
  FLOAT_LITS = [0.0, -0.0, 0.1, 0.2, 0.5, 1.5, 2.0, 3.25, -7.5, 1e15, 1e16, 1e-5, 1e-4, 1e300, -1e300, 5e-324,
                123.456, 1e22, 9007199254740993.0, 0.30000000000000004, 2.5, -2.5].freeze

  # 段階18 の `[:enum, kind, ...]` の種類: [受け手が Hash か, ブロックの引数の数, ブロックの式の型（nil ならブロックなし）]
  ENUM_KINDS = {
    "sum" => [false, 0, nil], "bsum" => [false, 1, :int], "selsum" => [false, 1, :bool], "rejsum" => [false, 1, :bool],
    "hmapsum" => [true, 2, :int], "hselsize" => [true, 2, :bool], "hsum" => [true, 2, :int],
    # 段階19（docs/decisions/2026-12-01-count-sort-inject.md）
    "count" => [false, 0, nil], "bcount" => [false, 1, :bool], "hcount" => [true, 2, :bool], "min" => [false, 0, nil],
    "max" => [false, 0, nil], "sort0" => [false, 0, nil], "inj" => [false, 2, :int], "inj1" => [false, 2, :int],
    # 段階20（docs/decisions/2026-12-01-each-with-index.md）。`a.each_with_index { |x, y| e }.size`
    "ewi" => [false, 2, :int]
  }.freeze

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
  #   [:arr, [es]] [:size, a] [:index, a, e, n] [:map, a, x, e] [:new, cls] [:yield, e]
  #   [:bcall, recv, name, [args], y, [文..., 式]]   … ブロックつきの呼び出し（クラス K のメソッド）
  #   [:push, a, e] [:each, a, x, [文...]] [:times, e, i, [文...]]   … トップレベルの文
  #   [:float, x] [:send0, name, e]（`(e).to_f` / `(e).round` など。段階6）
  #   [:jump, "next"|"break", c, e or nil]  … ブロックの本体の文 `next (e) if c`（段階7）
  #   [:block_given] [:kcall, recv, name, [args]]（ブロックなしの呼び出し。段階7）
  #   [:and, a, b] [:or, a, b] [:not, a] [:case, s, [[n, ...], ...], [e, ...], else]（段階10）
  #   [:opassign, name, op, e]                 … 文 `name op= e`（段階10）
  #   [:incl, lo, hi, excl, e]                 … `((lo..hi).include?(e))`（段階11。case のパターンは Integer か [lo, hi, excl]）
  #   [:reach, a, b, excl, i, [文...]]          … 文 `(((a) % 4)..((b) % 4)).each do |i| ... end`（段階11）
  #   [:ret, c, e]                             … メソッドの本体の文 `return (e) if c`（段階12）
  #   [:proc, lam, [params], [文..., 式]]       … `proc { |r1| ... }` / `lambda { |r1| ... }`（段階13）
  #   [:pcall, q, [args]]                      … `q.call(args)`（段階13）
  #   [:bpcall, m, [args], y, [文..., 式]]       … `m(args) { |y| ... }`（&b を受け取るメソッド。段階13）
  #   [:ppass, m, [args], q]                   … `m(args, &q)`（段階13）
  #   [:dowhile, w, until, [文...]]             … 文 `begin w -= 1; 文...; end while (w > 0)` / `end until (w <= 0)`（段階15）
  #   [:hlit, [[k, v], ...], d]                … `{((k) % 5) => (v), ...}`（d が nil でなければ `Hash.new(d)`。段階17）
  #   [:hfetch, h, k, d] [:hsize, h]          … `h.fetch(((k) % 5), (d))`・`h.size`（段階17）
  #   [:hset, h, k, v] [:hdel, h, k]           … 文 `h[((k) % 5)] = (v)`・`h.delete(((k) % 5))`（段階17）
  #   [:heach, h, k, v, [文...]]               … 文 `h.each do |k, v| ... end`（段階17）
  #   [:p, e]                                  … `p(e)`（値は e。段階29）
  #   [:enum, kind, recv, [params], e or nil]  … `recv.sum`・`recv.sum { |x| e }`・`recv.select { |x| e }.sum` など（段階18。ENUM_KINDS）
  #   [:str, s]                                … String のリテラル（段階35）
  #   [:sbin, op, a, b]                        … `(a + b)`（String どうし）・`(a * n)`（n は Integer）（段階35）
  #   [:msend, ty, recv, name, [args]]         … `(recv).name`・`(recv).name(args)`・`(recv << arg)`。ty は値の型（段階35）
  #   [:bloop, recv, name, [args], x, [文...]]   … 文 `(recv).name(args) do |x| ... end`（upto・downto・each_char・each_slice。段階35）
  #   [:sym, name] [:const, name]              … Symbol のリテラル `:name`・定数 `NAME`（段階38）
  #   [:symcase, e, [[[名前...], e]...], e]     … `(case e when :a, :b then e ... else e end)`（段階38）
  #   [:shlit, [[名前, e]...]]                  … Symbol をキーにした Hash `{a: (e), ...}`（段階38）
  #   [:sfetch, h, e, d]                       … `h.fetch(e, (d))`（段階38）
  #   [:const_set, name, e]                    … 文 `NAME = e`（段階38）
  #   [:masgn, [名前...], [e...]]               … 文 `a, b = e1, e2`（段階38）
  # メソッド: { name:, params: [..], ret: :int|:bool, rec:, body: [文..., 式], blk: true（`&b` を受け取る。段階13） }
  # クラス: { name: "K", methods: [{ name:, params: ["p0"], ret: :int, rec: false, body: [文..., 式] }] }
  #   [:begres, [文...], [[[クラス...], 変数 or nil, [文...]]...], [文...] or nil]
  #                                            … 文 `begin ... rescue C => ex ... ensure ... end`（段階39）
  #   [:raiseif, cond, クラス or nil, msg]      … 文 `raise C, (msg) if cond`（クラスが nil なら `raise (msg) if cond`。段階39）
  #   [:isa, e, クラス]                         … `(e).is_a?(C)`（段階39）
  #   [:resmod, e1, e2]                         … `(e1 rescue e2)`（段階39）
  #   [:exmsg, 変数]                            … `ex.message`（段階39）
  # メソッドの defaults: [e...]（後ろの引数の既定値）と rescue: [[クラス...], 変数 or nil, [文...]]（メソッドの本体の rescue。段階39）
  # プログラム: { methods: [...], klass: クラス or nil, stmts: [...] }

  class Gen
    def initialize(rng, max_depth: 3, proc_rng: nil, procs: nil, ext_rng: nil, builtin_rng: nil, builtins: nil, l1_rng: nil, l1: nil,
                   exc_rng: nil)
      @rng = rng
      # 段階39: 既定引数・is_a?・raise・rescue・ensure の文の中身を決める乱数（L1 の文を足すプログラムだけ。nil なら足さない）
      @exc_rng = exc_rng
      # 段階38: Symbol・定数・多重代入の文を足すかどうかと中身を決める乱数（nil なら足さない。`--l1` で全部のプログラムに足す）
      @l1_rng = l1_rng
      @l1_on = l1.nil? ? (l1_rng ? l1_rng.rand < 0.35 : false) : l1
      # 段階35: 段階34 の組み込みメソッドの文を足すかどうかと中身を決める乱数（nil なら足さない）
      @builtin_rng = builtin_rng
      @builtins_on = builtins.nil? ? (builtin_rng ? builtin_rng.rand < 0.35 : false) : builtins
      # 段階14: プログラムの最後に足すものを決める乱数（nil なら足さない）
      @ext_rng = ext_rng
      @max_depth = max_depth
      # 段階13: Proc を作るかどうかだけは別の乱数で決める（作らないプログラムは段階12までと同じになる）。
      # procs: true なら必ず作る（harness/fuzz.rb --procs）
      @procs_on = procs.nil? ? (proc_rng ? proc_rng.rand < 0.35 : false) : procs
      @pinfo = {}
      @pfresh = 0
    end

    def program
      methods = []
      @rng.rand(0..3).times { |i| methods << gen_method("m#{i}", methods) }
      @blocks = chance(0.5)
      @floats = chance(0.4)
      @fresh = 0
      klass = @blocks && chance(0.6) ? gen_class : nil
      scope = {}
      stmts = []
      stmts << [:assign, "k", [:new, klass[:name]]] if klass
      scope["k"] = :obj if klass
      @rng.rand(@blocks ? 2..7 : 1..5).times { stmts << top_stmt(methods, scope, klass) }
      stmts << [:puts, expr(:int, @max_depth, { methods:, scope: })] unless stmts.any? { !%i[assign push].include?(_1[0]) }
      extend_stage14(methods, klass, scope, stmts) if @ext_rng
      extend_stage15(methods, scope, stmts) if @ext_rng
      callable = methods.dup # 段階16 の hN・rN（proc を受け取る・作る）は、段階17 の式からも呼ばない
      extend_stage16(methods, scope, stmts) if @ext_rng
      extend_stage17(scope, callable, stmts) if @ext_rng
      extend_stage18(scope, callable, stmts) if @ext_rng
      extend_stage35(scope, callable, stmts) if @builtins_on
      extend_stage38(methods, callable, scope, stmts) if @l1_on
      extend_stage39(methods, callable, scope, stmts) if @l1_on && @exc_rng
      { methods:, klass:, stmts: }
    end

    # 段階39（docs/decisions/2026-12-02-raise-rescue-defaults.md）: 既定引数（引数の数のエラーを含む）・is_a?・raise・rescue・ensure。
    # Spinel モードの整数のあふれ（RangeError）を rescue すると意味論の対象外なので、生成した式を含む本体は StandardError
    # （クラスなしの rescue と `x rescue y`）で捕まえない
    EXC_RAISE = %w[ArgumentError TypeError KeyError IndexError RuntimeError].freeze
    EXC_RESCUE = %w[ArgumentError TypeError KeyError IndexError RuntimeError ZeroDivisionError].freeze
    ISA_CLASSES = %w[Integer Numeric Comparable Float String Object].freeze

    def extend_stage39(methods, callable, scope, stmts)
      r = @exc_rng
      ctx = { methods: callable, scope: }
      e = -> { expr(:int, @max_depth - 1, ctx) }
      small = -> { [:int, r.rand(-3..9)] }
      # 既定引数のメソッド（既定値は前の引数を使ってよい）。本体の ZeroDivisionError をメソッドの rescue で捕まえることもある
      dn = "dm#{methods.size}"
      m1 = { methods: callable, scope: { "p0" => :int } }
      dflt = r.rand < 0.5 ? [:bin, "+", [:var, "p0"], small.call] : expr(:int, 1, m1)
      body = [expr(:int, 2, { methods: callable, scope: { "p0" => :int, "p1" => :int } })]
      dm = { name: dn, params: %w[p0 p1], ret: :int, rec: false, body:, defaults: [dflt] }
      dm[:rescue] = [["ZeroDivisionError"], nil, [small.call]] if r.rand < 0.5
      methods << dm
      stmts << [:puts, [:call, dn, [e.call]]]
      stmts << [:puts, [:call, dn, [e.call, e.call]]] if r.rand < 0.6
      if r.rand < 0.3
        ex = fresh("ex")
        args = r.rand < 0.5 ? [] : [e.call, e.call, e.call]
        stmts << [:begres, [[:puts, [:call, dn, args]]], [[["ArgumentError"], ex, [[:puts, [:exmsg, ex]]]]], nil]
      end
      # 例外を起こすメソッド（呼び出しの外で捕まえると、呼び出した側の変数に戻る）
      if r.rand < 0.5
        rn = "rm#{methods.size}"
        cls = EXC_RAISE[r.rand(EXC_RAISE.size)]
        methods << { name: rn, params: ["p0"], ret: :int, rec: false,
                     body: [[:raiseif, [:bin, "<", [:var, "p0"], [:int, 0]], cls, [:str, "neg"]], [:bin, "-", [:var, "p0"], [:int, 1]]] }
        ex = fresh("ex")
        stmts << [:begres, [[:puts, [:call, rn, [e.call]]]], [[[cls], ex, [[:puts, [:exmsg, ex]]]]], nil]
      end
      # begin ... rescue ... ensure
      r.rand(1..2).times do
        risky = false
        bd = []
        if r.rand < 0.5
          bd << [:puts, e.call]
          risky = true
        end
        cls = EXC_RAISE[r.rand(EXC_RAISE.size)]
        msg = r.rand < 0.5 ? [:str, "m#{r.rand(10)}"] : [:send0, "to_s", small.call]
        bd << [:raiseif, r.rand < 0.3 ? [:true] : expr(:bool, @max_depth - 1, ctx), cls == "RuntimeError" && r.rand < 0.5 ? nil : cls, msg]
        bd << [:puts, [:bin, "/", small.call, small.call]] if r.rand < 0.4
        bd << [:puts, [:str, "after"]]
        pool = EXC_RESCUE.shuffle(random: r)
        arms = Array.new(r.rand(1..2)) do
          cs = pool.shift(r.rand(1..2))
          ex = r.rand < 0.6 ? fresh("ex") : nil
          [cs, ex, [[:puts, ex ? [:exmsg, ex] : [:str, "rescued #{cs.join(' ')}"]]]]
        end
        arms << [[], nil, [[:puts, [:str, "other"]]]] if !risky && r.rand < 0.4
        ens = r.rand < 0.4 ? [[:puts, [:str, "ensure"]]] : nil
        stmts << [:begres, bd, arms, ens]
      end
      # `x rescue y`（オーバーフローしない式だけ）と is_a?
      stmts << [:puts, [:resmod, [:bin, r.rand < 0.5 ? "/" : "%", small.call, small.call], small.call]] if r.rand < 0.5
      r.rand(1..2).times { stmts << [:puts, [:isa, r.rand < 0.8 ? e.call : [:str, "s"], ISA_CLASSES[r.rand(ISA_CLASSES.size)]]] }
    end

    # 段階38（docs/decisions/2026-12-02-symbol-const-masgn.md）: 定数（メソッドの中からの参照と、代入より前の参照の NameError）・
    # Symbol（変数・==・case・Symbol をキーにした Hash）・多重代入（右辺が複数・入れ替え・配列の分解・繰り返しの中）
    SYMS = %w[a b c ok ng x? y!].freeze

    def extend_stage38(methods, callable, scope, stmts)
      r = @l1_rng
      ctx = { methods: callable, scope: }
      e = -> { expr(:int, @max_depth - 1, ctx) }
      sym = -> { [:sym, SYMS[r.rand(SYMS.size)]] }
      c = fresh("LIM")
      cm = nil
      if r.rand < 0.4
        cm = "cm#{methods.size}"
        methods << { name: cm, params: ["p0"], ret: :int, rec: false, body: [[:bin, "+", [:var, "p0"], [:const, c]]] }
        # 代入より前に呼ぶと NameError（CRuby と Spinel で同じ）
        stmts << [:puts, [:call, cm, [e.call]]] if r.rand < 0.15
      end
      stmts << [:const_set, c, e.call]
      stmts << [:puts, [:bin, "-", [:const, c], e.call]]
      stmts << [:puts, [:call, cm, [e.call]]] if cm
      sv = fresh("sy")
      stmts << [:assign, sv, [:if, expr(:bool, @max_depth - 1, ctx), sym.call, sym.call]]
      r.rand(1..3).times do
        stmts <<
          case r.rand(5)
          when 0 then [:puts, [:var, sv]]
          when 1 then [:p, [:var, sv]]
          when 2 then [:puts, [:bin, r.rand < 0.5 ? "==" : "!=", [:var, sv], sym.call]]
          when 3
            # 同じパターンや同じキーを2回書くと CRuby が stderr に警告を出し、例外のクラスの読み取りとずれるので、重ならないように選ぶ
            pats = SYMS.sample(r.rand(1..4), random: r)
            arms = pats.size >= 2 && r.rand < 0.5 ? [[pats[0..0], e.call], [pats[1..], e.call]] : [[pats, e.call]]
            [:puts, [:symcase, [:var, sv], arms, e.call]]
          else
            h = fresh("hs")
            stmts << [:assign, h, [:shlit, SYMS.sample(r.rand(1..3), random: r).map { [_1, e.call] }]]
            stmts << [:p, [:var, h]] if r.rand < 0.3
            [:puts, [:sfetch, h, [:var, sv], e.call]]
          end
      end
      x = fresh("mx")
      y = fresh("my")
      if r.rand < 0.5
        stmts << [:masgn, [x, y], [e.call, e.call]]
      else
        z = fresh("mz")
        stmts << [:masgn, [x, y, z], [[:arr, Array.new(r.rand(2..4)) { e.call }]]]
        stmts << [:p, [:var, z]]
      end
      stmts << [:masgn, [x, y], [[:var, y], [:var, x]]] if r.rand < 0.5
      if r.rand < 0.4
        v = fresh("mv")
        stmts << [:times, e.call, v, [[:masgn, [x, y], [[:var, y], [:bin, "-", [:var, x], [:var, y]]]]]]
      end
      stmts << [:puts, [:bin, "-", [:var, x], [:var, y]]]
      scope[x] = :int
      scope[y] = :int
    end

    # 段階35: 段階34 の組み込みメソッド（Integer・Array・String）を使う文
    STR_LITS = ["", "a", "ab c", "  x  y ", "Hello World", "a,b,,c,", ",", "--", "Ruby", "a-b-c"].freeze
    SEPS = [",", " ", "", "-", "ab", "--"].freeze

    def extend_stage35(scope, methods, stmts)
      r = @builtin_rng
      ctx = { methods:, scope: }
      e = -> { expr(:int, @max_depth - 1, ctx) }
      ms = ->(ty, recv, name, args = []) { [:msend, ty, recv, name, args] }
      a = fresh("aa")
      av = [:var, a]
      stmts << [:assign, a, [:arr, Array.new(r.rand(0..4)) { e.call }]]
      s = fresh("ss")
      sv = [:var, s]
      stmts << [:assign, s, str_expr(r, e, 2)]
      sep = -> { [:str, SEPS[r.rand(SEPS.size)]] }
      sarr = lambda do
        case r.rand(3)
        when 0 then ms.(:arr, sv, "split")
        when 1 then ms.(:arr, str_expr(r, e, 1), "split", [sep.call])
        else ms.(:arr, sv, "chars")
        end
      end
      r.rand(3..7).times do
        if r.rand < 0.3
          stmts.concat(block_builtin(r, ctx, e, av, sv))
          next
        end
        stmts <<
          case r.rand(14)
          when 0 then ms.(:arr, av, "<<", [e.call])
          when 1 then [:puts, ms.(:bool, e.call, %w[even? odd? zero?][r.rand(3)])]
          when 2 then [:puts, ms.(:int, e.call, "abs")]
          when 3 then [:puts, ms.(:str, chr_arg(e), "chr")]
          when 4 then [:puts, ms.(:any, av, %w[first last][r.rand(2)])]
          when 5 then [:puts, r.rand < 0.5 ? ms.(:bool, av, "empty?") : ms.(:bool, av, "include?", [e.call])]
          when 6 then [:puts, r.rand < 0.5 ? ms.(:arr, av, "reverse") : ms.(:str, av, "join", r.rand < 0.5 ? [] : [sep.call])]
          when 7 then [:puts, ms.(:str, sv, %w[reverse upcase downcase][r.rand(3)])]
          when 8 then [:puts, r.rand < 0.5 ? ms.(:bool, sv, "empty?") : ms.(:bool, sv, "include?", [str_expr(r, e, 1)])]
          when 9 then [:puts, ms.(:int, str_expr(r, e, 1), "ord")]
          when 10 then [:puts, sarr.call]
          when 11
            xs = sarr.call
            case r.rand(4)
            when 0 then [:puts, ms.(:int, xs, "length")]
            when 1 then [:puts, ms.(:str, ms.(:arr, xs, "reverse"), "join", [sep.call])]
            when 2 then [:puts, ms.(:bool, xs, "include?", [str_expr(r, e, 1)])]
            else [:puts, ms.(:any, xs, %w[first last][r.rand(2)])]
            end
          when 12 then [:assign, s, str_expr(r, e, 2)]
          else [:puts, ms.(:any, ms.(:arr, av, "reverse"), "first")]
          end
      end
    end

    # 段階35: ブロックつきの upto・downto・each_char・each_slice の文。upto・downto の終わりは、ブロックの中で書き換えない新しい変数にする
    # （終わりの変数をブロックの中で書き換えると Spinel だけ回数が変わる。reports/2026-12-02-upto-limit-reread.md）
    def block_builtin(r, ctx, e, av, sv)
      outer = vars(ctx, :int)
      case r.rand(4)
      when 0, 1
        lim = fresh("u")
        i = fresh("i")
        name = r.rand(2).zero? ? "upto" : "downto"
        start = name == "upto" ? [:bin, "%", e.call, [:int, 3]] : [:bin, "+", [:bin, "%", e.call, [:int, 3]], [:int, 2]]
        [[:assign, lim, [:bin, "%", e.call, [:int, 4]]],
         [:bloop, start, name, [[:var, lim]], i, block_body(ctx, i)]]
      when 2
        c = fresh("c")
        cv = [:var, c]
        body = [[:puts, [:msend, :str, cv, %w[upcase reverse downcase][r.rand(3)], []]]]
        body << [:opassign, outer[r.rand(outer.size)], "+", [:msend, :int, cv, "ord", []]] unless outer.empty?
        body.insert(r.rand(0..body.size), [:jump, r.rand(2).zero? ? "next" : "break", [:msend, :bool, sv, "include?", [cv]], nil]) if r.rand < 0.3
        [[:bloop, sv, "each_char", [], c, body]]
      else
        sl = fresh("sl")
        slv = [:var, sl]
        body = [[:puts, r.rand < 0.5 ? slv : [:msend, :int, slv, "sum", []]]]
        body << [:opassign, outer[r.rand(outer.size)], "+", [:msend, :int, slv, "size", []]] unless outer.empty?
        body << [:jump, "break", [:msend, :bool, slv, "include?", [e.call]], nil] if r.rand < 0.3
        [[:bloop, av, "each_slice", [[:int, r.rand(1..3)]], sl, body]]
      end
    end

    # `(((e) % 95) + 32)`（印字できる ASCII。chr の引数）
    def chr_arg(e) = [:bin, "+", [:bin, "%", e.call, [:int, 95]], [:int, 32]]

    def str_expr(r, e, d)
      return [:str, STR_LITS[r.rand(STR_LITS.size)]] if d <= 0 || r.rand < 0.35

      ms = ->(recv, name) { [:msend, :str, recv, name, []] }
      case r.rand(5)
      when 0 then ms.(chr_arg(e), "chr")
      when 1 then [:sbin, "+", str_expr(r, e, d - 1), str_expr(r, e, d - 1)]
      when 2 then [:sbin, "*", str_expr(r, e, d - 1), [:bin, "%", e.call, [:int, 4]]]
      else ms.(str_expr(r, e, d - 1), %w[reverse upcase downcase][r.rand(3)])
      end
    end

    # 段階14: yield で呼ばれるブロックの return、`&b` に渡すブロックの break、Integer の桁数つきの丸め（それぞれ半分くらい）
    def extend_stage14(methods, klass, scope, stmts)
      ctx = { methods:, scope: }
      if klass && @ext_rng.rand < 0.5
        name = "r#{methods.size}"
        mscope = { "p0" => :int, "k" => :obj }
        mctx = { methods:, scope: mscope }
        km = pick(klass[:methods])
        y = fresh("y")
        inner = mctx.merge(scope: mscope.merge(y => :int))
        blk = [[:ret, expr(:bool, @max_depth - 1, inner), expr(:int, @max_depth - 1, inner)], expr(:int, @max_depth - 1, inner)]
        body = [[:assign, "k", [:new, klass[:name]]],
                [:assign, "v0", [:bcall, "k", km[:name], [expr(:int, @max_depth - 1, mctx)], y, blk]]]
        mscope["v0"] = :int
        body << expr(:int, @max_depth - 1, mctx)
        methods << { name:, params: ["p0"], ret: :int, rec: false, body: }
        stmts << [:puts, [:call, name, [expr(:int, @max_depth - 1, ctx)]]]
      end
      blks = methods.select { _1[:blk] && _1[:ret] == :int }
      if !blks.empty? && @ext_rng.rand < 0.5
        m = pick(blks)
        args = m[:params].each_with_index.map do |_, i|
          a = expr(:int, @max_depth - 1, ctx)
          m[:rec] && i.zero? ? [:bin, "%", a, [:int, REC_MOD]] : a
        end
        y = pfresh("y")
        inner = ctx.merge(scope: scope.merge(y => :int))
        body = [[:jump, "break", expr(:bool, @max_depth - 1, inner), expr(:int, @max_depth - 1, inner)],
                expr(:int, @max_depth - 1, inner)]
        stmts << [:puts, [:bpcall, m[:name], args, y, body]]
      end
      if @ext_rng.rand < 0.5
        f = pick(%w[floor ceil round truncate])
        # 受け手は 10^15 で割った余りにする（結果が int64 を超える丸めは、Spinel が例外にせず違う値を返す既知の差。
        # reports/2026-12-01-int-round-digits-overflow.md。意味論の Spinel モードは対象外にするので、比べても意味がない）
        stmts << [:puts, [:send0, "#{f}(-#{@rng.rand(1..18)})", [:bin, "%", expr(:int, @max_depth - 1, ctx), [:int, 10**15]]]]
      end
    end

    # 段階15: begin ... end while / until（3割くらい。while を含むプログラムは Spinel モードのあふれが対象外になるので多くしない）
    def extend_stage15(methods, scope, stmts)
      return unless @ext_rng.rand < 0.3
      ctx = { methods:, scope: }
      w = fresh("w")
      stmts << [:assign, w, [:bin, "%", expr(:int, @max_depth - 1, ctx), [:int, 4]]]
      stmts << [:dowhile, w, chance(0.5), block_body(ctx, w)]
    end

    # 段階17: Integer をキーと値にした Hash（3割くらい）
    def extend_stage17(scope, methods, stmts)
      return unless @ext_rng.rand < 0.3
      ctx = { methods:, scope: }
      e = -> { expr(:int, @max_depth - 1, ctx) }
      h = fresh("hh")
      lit = @ext_rng.rand < 0.2 ? [:hlit, [], e.call] : [:hlit, Array.new(@ext_rng.rand(0..3)) { [e.call, e.call] }, nil]
      stmts << [:assign, h, lit]
      @ext_rng.rand(2..4).times do
        stmts <<
          case @ext_rng.rand(6)
          when 0 then [:hset, h, e.call, e.call]
          when 1 then [:hdel, h, e.call]
          when 2 then [:puts, [:hfetch, h, e.call, e.call]]
          when 3 then [:puts, [:hsize, h]]
          else
            k = fresh("k")
            v = fresh("v")
            [:heach, h, k, v, block_body(ctx.merge(scope: scope.merge(k => :int)), v)]
          end
      end
    end

    # 段階18: 配列と Hash の map・select・reject・sum（3割くらい）
    def extend_stage18(scope, methods, stmts)
      return unless @ext_rng.rand < 0.3
      ctx = { methods:, scope: }
      e = -> { expr(:int, @max_depth - 1, ctx) }
      a = fresh("aa")
      stmts << [:assign, a, [:arr, Array.new(@ext_rng.rand(0..4)) { e.call }]]
      h = fresh("hh")
      # 空の `{}` は Spinel がキーを String と決めてしまい、Integer として使うとコンパイルを断る（reports/2026-12-01-empty-hash-literal-string-key.md）
      stmts << [:assign, h, [:hlit, Array.new(@ext_rng.rand(1..3)) { [e.call, e.call] }, nil]]
      @ext_rng.rand(2..4).times do
        kind = ENUM_KINDS.keys[@ext_rng.rand(ENUM_KINDS.size)]
        recv_hash, nparams, body_type = ENUM_KINDS[kind]
        # 段階35: トップレベルの変数 `x<n>` と重ならない名前にする（重なると Prism の読み直しと合わない。seed 605:44）
        params = Array.new(nparams) { fresh(_1.zero? ? "bx" : "by") }
        inner = ctx.merge(scope: scope.merge(params.to_h { [_1, :int] }))
        body = body_type && expr(body_type, @max_depth - 1, inner)
        stmts << [:puts, [:enum, kind, recv_hash ? h : a, params, body]]
      end
      # 段階20: Hash をそのまま puts する（`{k => v}` の形）
      stmts << [:puts, [:var, h]] if @ext_rng.rand < 0.3
      # 段階21: 配列をそのまま puts する（1要素1行）のと、配列と Hash を入れ子にした配列の to_s
      return unless @ext_rng.rand < 0.3
      stmts << [:puts, [:var, a]]
      stmts << [:puts, [:send0, "to_s", [:arr, [[:var, a], [:arr, [e.call]], [:var, h]]]]]
    end

    # 段階16: 作ったメソッドが動いている間の proc の return（3割くらい）
    def extend_stage16(methods, scope, stmts)
      return unless @ext_rng.rand < 0.3
      # 式の中から呼ぶメソッドには hN・rN を入れない（hN は proc を受け取る）
      ctx = { methods: methods.dup, scope: }
      h = "h#{methods.size}"
      methods << { name: h, params: %w[f x], ret: :int, rec: false,
                   body: [[:assign, "v", [:pcall, "f", [[:var, "x"]]]], [:bin, "+", [:var, "v"], [:int, 1]]] }
      name = "r#{methods.size}"
      mscope = { "p0" => :int }
      mctx = { methods: ctx[:methods], scope: mscope }
      y = pfresh("y")
      inner = mctx.merge(scope: mscope.merge(y => :int))
      pbody = [[:ret, expr(:bool, @max_depth - 1, inner), expr(:int, @max_depth - 1, inner)], expr(:int, @max_depth - 1, inner)]
      body = [[:assign, "q", [:proc, false, [y], pbody]],
              [:assign, "v0", [:pcall, "q", [expr(:int, @max_depth - 1, mctx)]]]]
      mscope["v0"] = :int
      body << [:assign, "v1", [:call, h, [[:var, "q"], expr(:int, @max_depth - 1, mctx)]]]
      mscope["v1"] = :int
      body << expr(:int, @max_depth - 1, mctx)
      methods << { name:, params: ["p0"], ret: :int, rec: false, body: }
      stmts << [:puts, [:call, name, [expr(:int, @max_depth - 1, ctx)]]]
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
      # 段階13: `&b` を受け取るメソッド（b は引数1つの Proc。b が書き換えるのはトップレベルの変数で、
      # メソッドの中からは見えないので、式の中でも呼ぶ）
      if @procs_on && chance(0.3)
        me[:blk] = true
        scope["b"] = :proc
        @pinfo["b"] = { arity: 1, mut: false, lam: false }
      end
      ctx = { methods: callees, scope: }
      body = []
      @rng.rand(0..2).times do |i|
        if @procs_on && chance(0.3)
          body << method_proc_stmt(ctx, "v#{i}")
          next
        end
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
      insert_return(body, ret, ctx)
      me.merge(body:)
    end

    # yield を使うクラス K（メソッドは引数1つで Integer を返す）
    def gen_class
      ms = Array.new(@rng.rand(1..2)) do |j|
        scope = { "p0" => :int }
        ctx = { methods: [], scope:, yield: true }
        body = []
        @rng.rand(0..2).times do |i|
          body << [:assign, "v#{i}", expr(:int, @max_depth - 1, ctx)]
          scope["v#{i}"] = :int
        end
        # yield を少なくとも1回は通るように、最後の式の前に1つ置く（半分は block_given? で守る。段階7）
        if body.none? { has_yield?(_1) }
          y = [:yield, expr(:int, @max_depth - 2, ctx)]
          y = [:if, [:block_given], y, expr(:int, @max_depth - 2, ctx)] if chance(0.5)
          body << [:assign, "v#{body.size}", y]
        end
        scope["v#{body.size - 1}"] = :int if body.last && body.last[0] == :assign
        body << expr(:int, @max_depth, ctx)
        insert_return(body, :int, ctx)
        { name: "y#{j}", params: ["p0"], ret: :int, rec: false, body: }
      end
      { name: "K", methods: ms }
    end

    # 段階12: メソッドの本体の最後の式より前に、`return (e) if c` を1つ置く（e はメソッドの戻り値と同じ型）。
    # 置いた位置より後で代入する変数は、まだ代入されていない（nil）ので、e と c には使わない
    def insert_return(body, ret, ctx)
      return unless chance(0.3)

      pos = @rng.rand(0..(body.size - 1))
      later = body[pos..].filter_map { _1[1] if _1[0] == :assign }
      assigned = body[0...pos].filter_map { _1[1] if _1[0] == :assign }
      scope = ctx[:scope].reject { |name, _| later.include?(name) && !assigned.include?(name) }
      c2 = ctx.merge(scope:)
      body.insert(pos, [:ret, expr(:bool, @max_depth - 1, c2), expr(ret, @max_depth - 1, c2)])
    end

    def has_yield?(e) = e.is_a?(Array) && (e[0] == :yield || e.any? { has_yield?(_1) })

    def fresh(prefix) = "#{prefix}#{@fresh += 1}"

    def top_stmt(methods, scope, klass = nil)
      ctx = { methods:, scope: }
      return proc_stmt(ctx) if @procs_on && chance(0.35)
      return block_stmt(ctx, klass) if @blocks && chance(0.6)

      r = @rng.rand
      ints = vars(ctx, :int)
      if !ints.empty? && r < 0.1
        [:opassign, pick(ints), pick(ARITH), expr(:int, @max_depth - 1, ctx)]
      elsif r < 0.3
        t = chance(0.8) ? :int : :bool
        t = :float if @floats && chance(0.5)
        name = "x#{scope.size}"
        e = expr(t, @max_depth, ctx)
        scope[name] = t
        [:assign, name, e]
      elsif r < 0.85
        t = chance(0.8) ? :int : :bool
        t = :float if @floats && chance(0.5)
        [:puts, expr(t, @max_depth, ctx)]
      else
        [:ifputs, expr(:bool, @max_depth - 1, ctx), expr(:int, @max_depth - 1, ctx)]
      end
    end

    # ---- Proc（段階13） ----

    def pfresh(prefix) = "#{prefix}#{@pfresh += 1}"

    # Proc を作る式。本体は外の Integer の変数への代入・複合代入・puts と、`next (e) if c`（lambda なら `return (e) if c` も）、
    # 最後に Integer の式。外の変数を書き換えるか puts するなら mut（呼び出しは文の直下だけ）
    def proc_lit(ctx, block: false)
      lam = block ? false : chance(0.4)
      params = Array.new(block ? 1 : @rng.rand(0..2)) { pfresh(block ? "y" : "r") }
      inner = ctx.merge(scope: ctx[:scope].merge(params.to_h { [_1, :int] }))
      # 再帰の停止を保証する第1引数 p0 には代入しない（メソッドの中の Proc が p0 を書き換えると再帰が止まらない）
      outer = vars(ctx, :int) - ["p0"]
      body = []
      mut = false
      @rng.rand(0..2).times do
        e = expr(:int, @max_depth - 1, inner)
        if !outer.empty? && chance(0.7)
          body << (chance(0.3) ? [:opassign, pick(outer), pick(ARITH), e] : [:assign, pick(outer), e])
        else
          body << [:puts, e]
        end
        mut = true
      end
      if chance(0.3)
        c = expr(:bool, @max_depth - 1, inner)
        v = expr(:int, @max_depth - 1, inner)
        body.insert(@rng.rand(0..body.size), lam && chance(0.5) ? [:ret, c, v] : [:jump, "next", c, v])
      end
      body << expr(:int, @max_depth - 1, inner)
      [[:proc, lam, params, body], { arity: params.size, mut:, lam: }]
    end

    def pcall(q, ctx)
      [:pcall, q, Array.new(@pinfo.fetch(q)[:arity]) { expr(:int, @max_depth - 1, ctx) }]
    end

    def method_proc_stmt(ctx, name)
      scope = ctx[:scope]
      procs = vars(ctx, :proc)
      if procs.empty? || chance(0.5)
        e, info = proc_lit(ctx)
        q = pfresh("q")
        @pinfo[q] = info
        scope[q] = :proc
        return [:assign, q, e]
      end
      scope[name] = :int
      [:assign, name, pcall(pick(procs), ctx)]
    end

    # トップレベルの Proc の文: 作る・呼ぶ（代入の右辺か puts の引数）・&b を受け取るメソッドを呼ぶ
    def proc_stmt(ctx)
      scope = ctx[:scope]
      procs = vars(ctx, :proc)
      blks = ctx[:methods].select { _1[:blk] }
      r = @rng.rand
      call =
        if procs.empty? || r < 0.4
          e, info = proc_lit(ctx)
          q = pfresh("q")
          @pinfo[q] = info
          scope[q] = :proc
          return [:assign, q, e]
        elsif !blks.empty? && r < 0.7
          m = pick(blks)
          args = m[:params].each_with_index.map do |_, i|
            a = expr(:int, @max_depth - 1, ctx)
            m[:rec] && i.zero? ? [:bin, "%", a, [:int, REC_MOD]] : a
          end
          ones = procs.select { @pinfo[_1][:arity] == 1 }
          if !ones.empty? && chance(0.4)
            [m[:ret], [:ppass, m[:name], args, pick(ones)]]
          else
            e, = proc_lit(ctx, block: true)
            [m[:ret], [:bpcall, m[:name], args, e[2][0], e[3]]]
          end
        else
          [:int, pcall(pick(procs), ctx)]
        end
      t, c = call
      if chance(0.5)
        name = "x#{scope.size}"
        scope[name] = t
        [:assign, name, c]
      else
        [:puts, c]
      end
    end

    # 配列・ブロック・yield のクラスを使う文（段階4・5）
    def block_stmt(ctx, klass)
      scope = ctx[:scope]
      arrs = vars(ctx, :arr)
      r = @rng.rand
      if klass && r < 0.25
        call = chance(0.2) ? kcall(klass, ctx) : bcall(klass, ctx)
        if chance(0.5)
          name = "x#{scope.size}"
          scope[name] = :int
          [:assign, name, call]
        else
          [:puts, call]
        end
      elsif arrs.empty? || r < 0.4
        name = "a#{scope.size}"
        es = Array.new(@rng.rand(1..4)) { expr(:int, @max_depth - 1, ctx) }
        scope[name] = :arr
        @lens ||= {}
        @lens[name] = es.size
        [:assign, name, [:arr, es]]
      else
        a = pick(arrs)
        case @rng.rand
        when 0...0.2 then [:push, a, expr(:int, @max_depth - 1, ctx)]
        when 0.2...0.5 then x = fresh("e"); [:each, a, x, block_body(ctx, x)]
        when 0.5...0.6 then i = fresh("i"); [:times, expr(:int, @max_depth - 1, ctx), i, block_body(ctx, i)]
        when 0.6...0.7 # 段階11
          i = fresh("i")
          [:reach, expr(:int, @max_depth - 1, ctx), expr(:int, @max_depth - 1, ctx), chance(0.5), i, block_body(ctx, i)]
        when 0.7...0.85
          x = fresh("e")
          e = expr(:int, @max_depth - 1, ctx.merge(scope: scope.merge(x => :int)))
          name = "a#{scope.size}"
          scope[name] = :arr
          @lens[name] = @lens.fetch(a)
          [:assign, name, [:map, a, x, e]]
        else [:puts, chance(0.5) ? [:size, a] : [:index, a, expr(:int, @max_depth - 1, ctx), @lens.fetch(a)]]
        end
      end
    end

    # each・times のブロックの本体: 外の Integer の変数への代入と puts（1〜2個）。
    # 段階7: ときどき `next if c` / `break if c` を間に入れる
    def block_body(ctx, x)
      inner = ctx.merge(scope: ctx[:scope].merge(x => :int))
      outer = vars(ctx, :int)
      body = Array.new(@rng.rand(1..2)) do
        e = expr(:int, @max_depth - 1, inner)
        if !outer.empty? && chance(0.6)
          # 段階10: 外の変数への複合代入 `x op= e`
          chance(0.3) ? [:opassign, pick(outer), pick(ARITH), e] : [:assign, pick(outer), e]
        else
          [:puts, e]
        end
      end
      body.insert(@rng.rand(0..body.size), [:jump, pick(%w[next break]), expr(:bool, @max_depth - 1, inner), nil]) if chance(0.35)
      body
    end

    # ブロックなしの呼び出し k.yN(e)（段階7）
    def kcall(klass, ctx)
      m = pick(klass[:methods])
      [:kcall, "k", m[:name], [expr(:int, @max_depth - 1, ctx)]]
    end

    # ブロックを渡す呼び出し k.yN(e) { |y| 代入...; 式 }
    def bcall(klass, ctx)
      m = pick(klass[:methods])
      y = fresh("y")
      inner = ctx.merge(scope: ctx[:scope].merge(y => :int))
      outer = vars(ctx, :int)
      body = []
      body << [:assign, pick(outer), expr(:int, @max_depth - 1, inner)] if !outer.empty? && chance(0.5)
      # 段階7: `next (e) if c` / `break (e) if c`
      if chance(0.35)
        body << [:jump, pick(%w[next break]), expr(:bool, @max_depth - 1, inner), expr(:int, @max_depth - 1, inner)]
      end
      body << expr(:int, @max_depth - 1, inner)
      [:bcall, "k", m[:name], [expr(:int, @max_depth - 1, ctx)], y, body]
    end

    def vars(ctx, t) = ctx[:scope].select { |_, ty| ty == t }.keys

    def expr(t, depth, ctx)
      return leaf(t, ctx) if depth <= 0 || chance(0.2)

      case t
      when :int then int_expr(depth, ctx)
      when :float then float_expr(depth, ctx)
      else bool_expr(depth, ctx)
      end
    end

    def float_literal
      chance(0.6) ? pick(FLOAT_LITS) : (@rng.rand * 2 - 1) * 10.0**@rng.rand(-8..20)
    end

    # Float の式（段階6）
    def float_expr(depth, ctx)
      d = depth - 1
      case @rng.rand
      when 0...0.5
        a = expr(:float, d, ctx)
        b = chance(0.7) ? expr(:float, d, ctx) : expr(:int, d, ctx)
        chance(0.2) ? [:bin, pick(FARITH), b, a] : [:bin, pick(FARITH), a, b]
      when 0.5...0.6 then [:neg, expr(:float, d, ctx)]
      when 0.6...0.75 then [:if, expr(:bool, d, ctx), expr(:float, d, ctx), expr(:float, d, ctx)]
      when 0.75...0.85 then [:send0, "to_f", expr(:int, d, ctx)]
      when 0.85...0.91
        # 段階9: Float#%。右辺は絶対値が 1 以上の 0 でないリテラル（積 y * mod がアンダーフローしないので、
        # CRuby と Spinel の符号の合わせ方が同じになる。docs/decisions/2026-11-30-float-mod-round.md）
        [:bin, "%", expr(:float, d, ctx), [:float, pick(FMOD_DIVISORS)]]
      when 0.91...0.95
        # 段階9: Float#round(n)（1 ≦ n ≦ 14）。正の値だけを丸める（負の値が -0.0 になる場合、Spinel は
        # 桁数がリテラルだと 0.0 を返す。reports/2026-11-30-float-round-literal-digits-negative-zero.md）
        f = expr(:float, d, ctx)
        # 段階13: 半分は Float#floor(n) / Float#ceil(n)（1 ≦ n ≦ 22。負の値もそのまま。-0.0 を 0.0 に直す違いはない）
        return [:send0, "#{pick(%w[floor ceil])}(#{@rng.rand(1..22)})", f] if chance(0.5)

        [:send0, "round(#{@rng.rand(1..14)})", [:if, [:bin, ">", f, [:float, 0.0]], f, [:float, 1.5]]]
      else leaf(:float, ctx)
      end
    end

    # Float を Integer にする（結果が int64 に収まり、NaN・無限大でないときだけ変換する形）
    def float_to_int(d, ctx)
      f = expr(:float, d, ctx)
      [:if, [:bin, "<", f, [:float, 1e15]],
       [:if, [:bin, ">", f, [:float, -1e15]], [:send0, pick(FTOI), f], [:int, 0]], [:int, 0]]
    end

    def leaf(t, ctx)
      vs = vars(ctx, t)
      return [:var, pick(vs)] if !vs.empty? && chance(0.6)
      return [:int, literal] if t == :int
      return [:float, float_literal] if t == :float

      chance(0.5) ? [:true] : [:false]
    end

    def int_expr(depth, ctx)
      d = depth - 1
      return [:yield, expr(:int, d, ctx)] if ctx[:yield] && chance(0.15)

      # 段階29: 式の途中の p（出力して値をそのまま返す）。ext_rng がないときは作らない（それまでのシードの形を変えない）
      return [:p, expr(:int, d, ctx)] if @ext_rng && @ext_rng.rand < 0.04

      return float_to_int(d, ctx) if @floats && chance(0.1)

      if @procs_on && chance(0.12)
        pure = vars(ctx, :proc).reject { @pinfo[_1][:mut] }
        return pcall(pick(pure), ctx) unless pure.empty?
      end

      arrs = vars(ctx, :arr)
      if !arrs.empty? && chance(0.15)
        a = pick(arrs)
        return chance(0.4) ? [:size, a] : [:index, a, expr(:int, d, ctx), @lens.fetch(a)]
      end
      case @rng.rand
      when 0...0.45 then [:bin, pick(ARITH), expr(:int, d, ctx), expr(:int, d, ctx)]
      when 0.45...0.55 then [:neg, expr(:int, d, ctx)]
      when 0.55...0.68 then [:if, expr(:bool, d, ctx), expr(:int, d, ctx), expr(:int, d, ctx)]
      when 0.68...0.72 then [pick(%i[and or]), expr(:int, d, ctx), expr(:int, d, ctx)] # 段階10
      when 0.72...0.78 then case_expr(d, ctx) # 段階10
      else call_expr(:int, d, ctx) || leaf(:int, ctx)
      end
    end

    def bool_expr(depth, ctx)
      d = depth - 1
      if @floats && chance(0.25)
        a = expr(:float, d, ctx)
        b = chance(0.6) ? expr(:float, d, ctx) : expr(:int, d, ctx)
        return chance(0.3) ? [:bin, pick(CMP), b, a] : [:bin, pick(CMP), a, b]
      end
      case @rng.rand
      when 0...0.45 then [:bin, pick(CMP), expr(:int, d, ctx), expr(:int, d, ctx)]
      when 0.45...0.53 then [:bin, pick(%w[== !=]), expr(:bool, d, ctx), expr(:bool, d, ctx)]
      when 0.53...0.65 then [:if, expr(:bool, d, ctx), expr(:bool, d, ctx), expr(:bool, d, ctx)]
      when 0.65...0.77 then [pick(%i[and or]), expr(:bool, d, ctx), expr(:bool, d, ctx)] # 段階10
      when 0.77...0.83 then [:not, expr(:bool, d, ctx)] # 段階10
      when 0.83...0.88 # 段階11
        lo = @rng.rand(-3..3)
        [:incl, lo, lo + @rng.rand(-1..4), chance(0.5), expr(:int, d, ctx)]
      else call_expr(:bool, d, ctx) || leaf(:bool, ctx)
      end
    end

    # `case/when`（段階10）。主語の半分は `(e % 5)` にして、パターンに当たりやすくする
    def case_expr(d, ctx)
      sub = expr(:int, d, ctx)
      sub = [:bin, "%", sub, [:int, 5]] if chance(0.5)
      arms = Array.new(@rng.rand(1..3)) do
        Array.new(@rng.rand(1..3)) do
          next @rng.rand(-2..5) unless chance(0.4)
          # 段階11: 範囲のパターン
          lo = @rng.rand(-2..4)
          [lo, lo + @rng.rand(-1..3), chance(0.5)]
        end
      end
      [:case, sub, arms, arms.map { expr(:int, d, ctx) }, expr(:int, d, ctx)]
    end

    def call_expr(t, d, ctx)
      me = ctx[:self]
      cands = ctx[:methods].select { _1[:ret] == t && !_1[:blk] }
      use_self = me && me[:ret] == t && @self_budget.positive? && chance(0.6)
      if use_self
        @self_budget -= 1
        rest = me[:params].drop(1).map { expr(:int, d, ctx) }
        args = [[:bin, "-", [:var, "p0"], [:int, 1]], *rest]
        return me[:blk] ? [:ppass, me[:name], args, "b"] : [:call, me[:name], args]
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
    when :float then e[1].to_s.start_with?("-") ? "(#{e[1]})" : e[1].to_s
    when :send0 then "(#{render_expr(e[2])}).#{e[1]}"
    when :true then "true"
    when :false then "false"
    when :nil then "nil"
    when :var then e[1]
    when :bin then "(#{render_expr(e[2])} #{e[1]} #{render_expr(e[3])})"
    when :neg then "-(#{render_expr(e[1])})"
    when :p then "p(#{render_expr(e[1])})"
    when :if then "(if #{render_expr(e[1])} then #{render_expr(e[2])} else #{render_expr(e[3])} end)"
    when :call then "#{e[1]}(#{e[2].map { render_expr(_1) }.join(', ')})"
    when :arr then "[#{e[1].map { render_expr(_1) }.join(', ')}]"
    when :size then "#{e[1]}.size"
    when :index then "#{e[1]}[(#{render_expr(e[2])} % #{e[3]})]"
    when :map then "#{e[1]}.map { |#{e[2]}| #{render_expr(e[3])} }"
    when :new then "#{e[1]}.new"
    when :yield then "yield(#{render_expr(e[1])})"
    when :block_given then "block_given?"
    when :and then "(#{render_expr(e[1])} && #{render_expr(e[2])})"
    when :or then "(#{render_expr(e[1])} || #{render_expr(e[2])})"
    when :not then "(!#{render_expr(e[1])})"
    when :incl then "((#{e[1]}#{e[3] ? '...' : '..'}#{e[2]}).include?(#{render_expr(e[4])}))"
    when :case
      pat = ->(p) { p.is_a?(Array) ? "#{p[0]}#{p[2] ? '...' : '..'}#{p[1]}" : p.to_s }
      whens = e[2].zip(e[3]).map { |ps, b| "when #{ps.map(&pat).join(', ')} then #{render_expr(b)}" }.join(" ")
      "(case #{render_expr(e[1])} #{whens} else #{render_expr(e[4])} end)"
    when :kcall then "#{e[1]}.#{e[2]}(#{e[3].map { render_expr(_1) }.join(', ')})"
    when :bcall
      body = e[5].map { render_stmt(_1) }.join("; ")
      "#{e[1]}.#{e[2]}(#{e[3].map { render_expr(_1) }.join(', ')}) { |#{e[4]}| #{body} }"
    when :proc
      ps = e[2].empty? ? "" : "|#{e[2].join(', ')}| "
      "#{e[1] ? 'lambda' : 'proc'} { #{ps}#{e[3].map { render_stmt(_1) }.join('; ')} }"
    when :pcall then "#{e[1]}.call(#{e[2].map { render_expr(_1) }.join(', ')})"
    when :bpcall
      "#{e[1]}(#{e[2].map { render_expr(_1) }.join(', ')}) { |#{e[3]}| #{e[4].map { render_stmt(_1) }.join('; ')} }"
    when :ppass then "#{e[1]}(#{[*e[2].map { render_expr(_1) }, "&#{e[3]}"].join(', ')})"
    # 段階17
    when :hlit
      if e[2] then "Hash.new(#{render_expr(e[2])})"
      else "{#{e[1].map { |k, v| "((#{render_expr(k)}) % 5) => (#{render_expr(v)})" }.join(', ')}}"
      end
    when :hfetch then "#{e[1]}.fetch(((#{render_expr(e[2])}) % 5), (#{render_expr(e[3])}))"
    when :hsize then "#{e[1]}.size"
    # 段階38
    when :sym then ":#{e[1]}"
    when :const then e[1]
    when :symcase
      whens = e[2].map { |ps, b| "when #{ps.map { ":#{_1}" }.join(', ')} then #{render_expr(b)}" }.join(" ")
      "(case #{render_expr(e[1])} #{whens} else #{render_expr(e[3])} end)"
    when :shlit then "{#{e[1].map { |k, v| "#{k}: (#{render_expr(v)})" }.join(', ')}}"
    when :sfetch then "#{e[1]}.fetch(#{render_expr(e[2])}, (#{render_expr(e[3])}))"
    # 段階39
    when :isa then "(#{render_expr(e[1])}).is_a?(#{e[2]})"
    when :resmod then "(#{render_expr(e[1])} rescue #{render_expr(e[2])})"
    when :exmsg then "#{e[1]}.message"
    # 段階35
    when :str then e[1].inspect
    when :sbin then "(#{render_expr(e[2])} #{e[1]} #{render_expr(e[3])})"
    when :msend
      if e[3] == "<<" then "(#{render_expr(e[2])} << #{render_expr(e[4][0])})"
      else "(#{render_expr(e[2])}).#{e[3]}#{e[4].empty? ? '' : "(#{e[4].map { render_expr(_1) }.join(', ')})"}"
      end
    # 段階18
    when :enum
      blk = e[3].empty? ? "" : " { |#{e[3].join(', ')}| #{render_expr(e[4])} }"
      case e[1]
      when "sum" then "#{e[2]}.sum"
      when "bsum", "hsum" then "#{e[2]}.sum#{blk}"
      when "selsum" then "#{e[2]}.select#{blk}.sum"
      when "rejsum" then "#{e[2]}.reject#{blk}.sum"
      when "hmapsum" then "#{e[2]}.map#{blk}.sum"
      when "hselsize" then "#{e[2]}.select#{blk}.size"
      # 段階19
      when "count", "min", "max" then "#{e[2]}.#{e[1]}"
      when "bcount", "hcount" then "#{e[2]}.count#{blk}"
      when "sort0" then "#{e[2]}.sort[0]"
      when "inj" then "#{e[2]}.inject#{blk}"
      when "inj1" then "#{e[2]}.inject(1)#{blk}"
      # 段階20
      when "ewi" then "#{e[2]}.each_with_index#{blk}.size"
      end
    else raise ArgumentError, "not an expression: #{e.inspect}"
    end
  end

  def render_stmt(s, indent = "")
    case s[0]
    when :assign then "#{indent}#{s[1]} = #{render_expr(s[2])}"
    when :opassign then "#{indent}#{s[1]} #{s[2]}= #{render_expr(s[3])}"
    when :puts then "#{indent}puts(#{render_expr(s[1])})"
    when :ifputs then "#{indent}if #{render_expr(s[1])}\n#{indent}  puts(#{render_expr(s[2])})\n#{indent}end"
    when :jump then "#{indent}#{s[1]}#{s[3] ? " (#{render_expr(s[3])})" : ''} if #{render_expr(s[2])}"
    when :ret then "#{indent}return (#{render_expr(s[2])}) if #{render_expr(s[1])}"
    when :push then "#{indent}#{s[1]}.push(#{render_expr(s[2])})"
    when :each, :times
      recv = s[0] == :each ? s[1] : "(#{render_expr(s[1])} % 4)"
      body = s[3].map { render_stmt(_1, "#{indent}  ") }.join("\n")
      "#{indent}#{recv}.#{s[0]} do |#{s[2]}|\n#{body}\n#{indent}end"
    when :dowhile
      body = [[:opassign, s[1], "-", [:int, 1]], *s[3]].map { render_stmt(_1, "#{indent}  ") }.join("\n")
      "#{indent}begin\n#{body}\n#{indent}end #{s[2] ? "until (#{s[1]} <= 0)" : "while (#{s[1]} > 0)"}"
    when :hset then "#{indent}#{s[1]}[((#{render_expr(s[2])}) % 5)] = (#{render_expr(s[3])})"
    when :hdel then "#{indent}#{s[1]}.delete(((#{render_expr(s[2])}) % 5))"
    when :const_set then "#{indent}#{s[1]} = #{render_expr(s[2])}"
    when :masgn then "#{indent}#{s[1].join(', ')} = #{s[2].map { render_expr(_1) }.join(', ')}"
    # 段階39
    when :raiseif then "#{indent}raise #{s[2] ? "#{s[2]}, " : ''}(#{render_expr(s[3])}) if #{render_expr(s[1])}"
    when :begres
      inner = "#{indent}  "
      out = ["#{indent}begin", *s[1].map { render_stmt(_1, inner) }]
      s[2].each do |cs, ex, hs|
        out << "#{indent}rescue#{cs.empty? ? '' : " #{cs.join(', ')}"}#{ex ? " => #{ex}" : ''}"
        out.concat(hs.map { render_stmt(_1, inner) })
      end
      if s[3]
        out << "#{indent}ensure"
        out.concat(s[3].map { render_stmt(_1, inner) })
      end
      out << "#{indent}end"
      out.join("\n")
    when :heach
      body = s[4].map { render_stmt(_1, "#{indent}  ") }.join("\n")
      "#{indent}#{s[1]}.each do |#{s[2]}, #{s[3]}|\n#{body}\n#{indent}end"
    when :bloop # 段階35
      body = s[5].map { render_stmt(_1, "#{indent}  ") }.join("\n")
      args = s[3].empty? ? "" : "(#{s[3].map { render_expr(_1) }.join(', ')})"
      "#{indent}(#{render_expr(s[1])}).#{s[2]}#{args} do |#{s[4]}|\n#{body}\n#{indent}end"
    when :reach
      body = s[5].map { render_stmt(_1, "#{indent}  ") }.join("\n")
      "#{indent}((#{render_expr(s[1])} % 4)#{s[3] ? '...' : '..'}(#{render_expr(s[2])} % 4)).each do |#{s[4]}|\n#{body}\n#{indent}end"
    else "#{indent}#{render_expr(s)}"
    end
  end

  def render(prog)
    defs = prog[:methods].map do |m|
      body = m[:body].map { render_stmt(_1, "  ") }.join("\n")
      # 段階39: 既定引数（後ろの引数）とメソッドの本体の rescue
      ps = m[:params].dup
      (m[:defaults] || []).each_with_index { |d, i| j = ps.size - m[:defaults].size + i; ps[j] = "#{ps[j]} = (#{render_expr(d)})" }
      res = ""
      if (rc = m[:rescue])
        res = "rescue#{rc[0].empty? ? '' : " #{rc[0].join(', ')}"}#{rc[1] ? " => #{rc[1]}" : ''}\n" +
              rc[2].map { render_stmt(_1, "  ") }.join("\n") + "\n"
      end
      "def #{m[:name]}(#{[*ps, *(m[:blk] ? ['&b'] : [])].join(', ')})\n#{body}\n#{res}end\n"
    end
    if (k = prog[:klass])
      ms = k[:methods].map do |m|
        body = m[:body].map { render_stmt(_1, "    ") }.join("\n")
        "  def #{m[:name]}(#{m[:params].join(', ')})\n#{body}\n  end"
      end
      defs << "class #{k[:name]}\n#{ms.join("\n")}\nend\n"
    end
    (defs + [prog[:stmts].map { render_stmt(_1) }.join("\n") + "\n"]).join("\n")
  end

  def generate(seed, max_depth: 3, procs: nil, builtins: nil, l1: nil)
    Gen.new(Random.new(seed), max_depth:, proc_rng: Random.new(seed ^ 0x5eed_13), procs:,
            ext_rng: Random.new(seed ^ 0x5eed_14), builtin_rng: Random.new(seed ^ 0x5eed_35), builtins:,
            l1_rng: Random.new(seed ^ 0x5eed_38), l1:, exc_rng: Random.new(seed ^ 0x5eed_39)).program
  end
end
