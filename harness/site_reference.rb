# frozen_string_literal: true

# GitHub Pages の文法のページ（syntax.html）と、意味論のページの構成子のリファレンスの中身（harness/site.rb が使う）。
#
# - site/syntax.yml: 章と節。BNF・説明・読み替えの例・Prism のノード・読んだ先の構成子
# - site/semantics.yml: Expr と TopStmt の構成子ごとの推論規則と説明
# - Lean のソース: 構成子（Syntax.lean）、翻訳 denote（RubyM.lean）、評価器 eval と runTop の場合（Eval.lean）、関数の定義の行
# - harness/ast.rb: 読み替えの例をその場で読んで、読んだ AST を Lean の項の形で出す（例と説明がずれないように）
#
# 抜けとずれは例外で止める: ast.rb が読む Prism のノードと Syntax.lean の構成子は、どれかの節に必ず書く。
# BNF の非終端記号・説明の [nt:]・[e:]・[s:] は定義されたものだけ。semantics.yml はすべての構成子を持つ。

require "yaml"
require_relative "ast"

module SiteRef
  module_function

  ROOT = File.expand_path("..", __dir__)

  def lines_of(rel) = File.readlines(File.join(ROOT, rel), chomp: true, encoding: "UTF-8")

  def load_yaml(rel) = YAML.safe_load(File.read(File.join(ROOT, rel), encoding: "UTF-8"))

  # ---- Lean のソース ----

  Ctor = Struct.new(:key, :name, :type, :args, :doc, :line, :denote, :denote_line, :eval_line)

  # `inductive T where` の `| name : A → B → T` と、その前の `/-- … -/`
  def inductive_ctors(type)
    rel = "lean/SpinelSem/Syntax.lean"
    lines = lines_of(rel)
    start = lines.index("inductive #{type} where") or raise "#{rel}: inductive #{type} がない"
    ctors = []
    doc = nil
    lines[(start + 1)..].each.with_index(start + 2) do |l, no|
      break if l.start_with?("  deriving")

      if doc&.end_with?("-/") == false
        doc << " " << l.strip
      elsif l =~ %r{\A  /-- ?(.*)\z}
        doc = +$1
      elsif l =~ /\A  \| (\w+)(?: : (.*))?\z/
        args = $2 ? $2.split(" → ")[0...-1] : []
        key = type == "Expr" ? $1 : "#{type}.#{$1}"
        ctors << Ctor.new(key, $1, type, args, doc&.delete_suffix("-/")&.strip, no)
        doc = nil
      end
    end
    ctors
  end

  # 関数の腕 `| pat => 右辺`（続きの行を含む）を、構成子の名前ごとに
  def arms(rel, head, pattern)
    lines = lines_of(rel)
    start = lines.index { _1.start_with?(head) } or raise "#{rel}: #{head} がない"
    out = {}
    cur = nil
    lines[(start + 1)..].each.with_index(start + 2) do |l, no|
      break unless l.start_with?("  ")

      if (m = pattern.match(l))
        cur = out[m[:name]] ||= { pat: m[:pat].to_s.strip, rhs: +m[:rhs].to_s, line: no }
      elsif cur && l.start_with?("    ")
        cur[:rhs] << " " << l.strip
      end
    end
    out
  end

  def ctors
    @ctors ||= begin
      expr = inductive_ctors("Expr")
      top = inductive_ctors("TopStmt")
      raise "Syntax.lean: Expr の構成子が読めない" if expr.size < 40

      den = arms("lean/SpinelSem/RubyM.lean", "def denote (call : Callee)", /\A  \| \.(?<name>\w+)(?<pat>.*?) => (?<rhs>.*)\z/)
      ev = arms("lean/SpinelSem/Eval.lean", "def eval (mode : IntMode) (ms : Methods)",
                /\A  \| (?:fuel|_) \+ 1, \.(?<name>\w+)(?<pat>[^,]*), st, \w+ =>(?<rhs>.*)\z/)
      top_ev = arms("lean/SpinelSem/Eval.lean", "def runTop (mode : IntMode)", /\A  \| ms, \.(?<name>\w+)(?<pat>[^:]*) :: rest, st =>(?<rhs>.*)\z/)
      expr.each do |c|
        arm = den.fetch(c.name) { raise "RubyM.lean: denote に .#{c.name} の場合がない" }
        c.denote = [arm[:pat], arm[:rhs]]
        c.denote_line = arm[:line]
        c.eval_line = ev.fetch(c.name) { raise "Eval.lean: eval に .#{c.name} の場合がない" }[:line]
      end
      top.each { |c| c.eval_line = top_ev.fetch(c.name) { raise "Eval.lean: runTop に .#{c.name} の場合がない" }[:line] }
      extra = den.keys - expr.map(&:name)
      raise "RubyM.lean: Syntax.lean にない構成子 #{extra.join(", ")}" unless extra.empty?

      (expr + top).to_h { [_1.key, _1] }
    end
  end

  # 意味論の芯のファイルの def・abbrev の名前と場所（翻訳と規則の中の名前をソースにつなぐ）
  def lean_defs
    @lean_defs ||= %w[Syntax Eval RubyM].map { File.join(ROOT, "lean/SpinelSem/#{_1}.lean") }.each_with_object({}) do |path, acc|
      rel = path.delete_prefix("#{ROOT}/")
      File.foreach(path, encoding: "UTF-8").with_index(1) do |l, no|
        next unless l =~ /\A(?:@\[[^\]]*\] )?(?:private |protected |noncomputable )*(?:def|abbrev) ([\w.']+)/

        acc[$1] ||= [rel, no]
      end
    end
  end

  # ---- syntax.yml ----

  def syntax = @syntax ||= load_yaml("site/syntax.yml")
  def semantics = @semantics ||= load_yaml("site/semantics.yml")

  def chapters = syntax.fetch("chapters")

  def sections = chapters.flat_map { _1["sections"] }

  def section_index = @section_index ||= chapters.each_with_index.flat_map { |c, i| c["sections"].each_with_index.map { |s, j| [s["id"], [s, "#{i + 1}.#{j + 1}"]] } }.to_h

  # 構成子 → それを読む節（最初のものが意味論のページでの置き場所）
  def ctor_sections = @ctor_sections ||= sections.each_with_object(Hash.new { _1[_2] = [] }) { |s, acc| (s["ast"] || []).each { acc[_1] << s } }

  # ---- BNF ----

  TOKEN = /\s+|'(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|«[^»]*»|::=|[a-z][a-z0-9-]*|[{}\[\]()|…]/

  # 規則の並び [[左辺, [選択肢の字句の並び, ...]], ...]
  def rules(grammar)
    grammar.to_s.lines.map(&:rstrip).reject(&:empty?).each_with_object([]) do |l, acc|
      if l =~ /\A([a-z][a-z0-9-]*) ::= (.*)\z/
        acc << [$1, [tokens($2)]]
      elsif l =~ /\A\s+\| (.*)\z/
        acc.last[1] << tokens($1)
      else
        raise "site/syntax.yml: BNF の行が読めない: #{l}"
      end
    end
  end

  def tokens(s)
    toks = s.scan(TOKEN).reject { _1.strip.empty? }
    raise "site/syntax.yml: BNF の字句が読めない: #{s}" unless toks.join.gsub(/\s/, "") == s.gsub(/\s/, "")

    # 選択肢の中の | は区切りの印として残す
    toks
  end

  def nonterminals
    @nonterminals ||= sections.each_with_object({}) do |s, acc|
      rules(s["grammar"]).each do |lhs, _|
        raise "site/syntax.yml: 非終端記号 #{lhs} が2回定義されている" if acc.key?(lhs)

        acc[lhs] = s["id"]
      end
    end
  end

  # ---- 確かめること ----

  def check!
    nts = nonterminals
    sections.each do |s|
      rules(s["grammar"]).each do |_, alts|
        alts.flatten.grep(/\A[a-z]/).each { |w| nts.key?(w) or raise "site/syntax.yml（#{s["id"]}）: 定義のない非終端記号 #{w}" }
      end
    end
    # ast.rb と、ast.rb が読み込む読み替えのファイル（ast_pattern.rb など）
    read_nodes = Dir[File.join(ROOT, "harness/ast*.rb")].sort.flat_map do |f|
      File.read(f, encoding: "UTF-8").scan(/Prism::(\w+Node)\b/).flatten
    end.uniq
    listed = sections.flat_map { _1["prism"] || [] }
    missing = read_nodes - listed
    raise "site/syntax.yml: harness/ast.rb が読む Prism のノードがどの節にもない: #{missing.join(", ")}" unless missing.empty?
    stale = listed - read_nodes
    raise "site/syntax.yml: harness/ast.rb が読まないノード: #{stale.join(", ")}" unless stale.empty?
    keys = ctors.keys
    unread = keys - ctor_sections.keys
    raise "site/syntax.yml: どの節の ast にもない構成子: #{unread.join(", ")}" unless unread.empty?
    unknown = ctor_sections.keys - keys
    raise "site/syntax.yml: Syntax.lean にない構成子: #{unknown.join(", ")}" unless unknown.empty?
    nosem = keys - semantics.keys
    raise "site/semantics.yml: 規則のない構成子: #{nosem.join(", ")}" unless nosem.empty?
    extra = semantics.keys - keys
    raise "site/semantics.yml: Syntax.lean にない構成子: #{extra.join(", ")}" unless extra.empty?
  end

  # ---- 説明の文 ----

  # `code`・[nt:x]・[e:x]・[s:x] を HTML に（page は "syntax" か "semantics"。同じページの中ならアンカーだけにする）
  def md(s, lang, page)
    here = ->(p) { p == page ? "" : "#{p}.html" }
    # YAML の折り返し（>-）は行の継ぎ目を空白にするので、日本語の文字どうしの間の空白は消す
    s = s.to_s.gsub(/(?<=[^\x00-\x7F]) (?=[^\x00-\x7F])/, "") if lang == "ja"
    Site.h(s.to_s).gsub(/`([^`]+)`/) { "<code>#{$1}</code>" }.gsub(/\[(nt|e|s):([\w.\-]+)\]/) do
      kind, x = $1, $2
      case kind
      when "nt"
        nonterminals.key?(x) or raise "site/*.yml: 定義のない非終端記号 [nt:#{x}]"
        %(<a class="nt" href="#{here.("syntax")}#nt-#{x}">#{x}</a>)
      when "e"
        ctors.key?(x) or raise "site/*.yml: Syntax.lean にない構成子 [e:#{x}]"
        %(<a href="#{here.("semantics")}##{ctor_anchor(x)}"><code>#{x}</code></a>)
      else
        sec, num = section_index.fetch(x) { raise "site/*.yml: ない節 [s:#{x}]" }
        %(<a href="#{here.("syntax")}#s-#{x}">#{num} #{Site.h(sec["title"].fetch(lang))}</a>)
      end
    end
  end

  def ctor_anchor(key) = key.start_with?("TopStmt.") ? "top-#{key.delete_prefix("TopStmt.")}" : "e-#{key}"

  def ctor_label(key) = key.start_with?("TopStmt.") ? key : "Expr.#{key}"

  # 規則の KaTeX。改行 `\\` を含む規則は gathered で囲む（表示数式の中の素の改行は LaTeX では効かない）
  def rule_tex(sem)
    r = sem.fetch("rule").strip
    r.include?("\\\\") ? "\\begin{gathered}#{r}\\end{gathered}" : r
  end

  # 言語ごとの文（en・ja の Hash か、どちらも同じ文字列）
  def pick(v, lang) = v.is_a?(Hash) ? v.fetch(lang) : v

  # BNF の HTML（左辺に id、非終端記号はその定義へのリンク）
  def grammar_html(grammar, lang)
    rows = rules(grammar).flat_map do |lhs, alts|
      alts.each_with_index.map do |toks, i|
        left = i.zero? ? %(<td class="lhs" id="nt-#{lhs}"><a class="nt" href="#nt-#{lhs}">#{lhs}</a></td><td class="op">::=</td>) : %(<td></td><td class="op">|</td>)
        "<tr>#{left}<td>#{toks.map { token_html(_1, lang) }.join(" ")}</td></tr>"
      end
    end
    %(<table class="grammar">#{rows.join}</table>)
  end

  def token_html(t, lang)
    case t
    when /\A'(.*)'\z/m, /\A"(.*)"\z/m then %(<code class="t">#{Site.h($1.gsub(/\\(.)/, '\1'))}</code>)
    when /\A«(.*)»\z/m
      en, ja = $1.split("|", 2)
      %(<i class="prose">#{Site.h(lang == "ja" && ja ? ja : en)}</i>)
    when /\A[a-z]/ then %(<a class="nt" href="#nt-#{t}">#{t}</a>)
    else %(<span class="meta">#{Site.h(t)}</span>)
    end
  end

  # ---- 読み替えの例（harness/ast.rb で読んだ AST を Lean の項に） ----

  # [表示する Ruby の行, 読んだ AST]。例の最後の行が最後のトップレベルの文になる
  def reading(src)
    out = SpinelAst.program("#{src}\n", "(site/syntax.yml)")
    last = out.last
    raise "site/syntax.yml: 例の最後の文が式でない: #{src}" unless last.is_a?(Hash) && last[:t] == "expr"

    [src.lines.last.strip, lean(last[:e])]
  rescue SpinelAst::Unsupported => e
    raise "site/syntax.yml: harness/ast.rb が読めない例 #{src.inspect}: #{e.message}"
  end

  OPS = { "+" => "add", "-" => "sub", "*" => "mul", "/" => "div", "%" => "mod", "<" => "lt", "<=" => "le", ">" => "gt",
          ">=" => "ge", "==" => "eq", "!=" => "ne" }.freeze

  # SpinelRun.lean の decodeExpr と同じ対応（JSON の t → Expr の構成子と引数の並び）
  LEAN = {
    "var" => ["var", %i[name s]], "assign" => ["assign", %i[name s], %i[value e]], "neg" => ["neg", %i[arg e]],
    "binop" => ["binop", %i[op op], %i[lhs e], %i[rhs e]], "op_call" => ["opCall", %i[op op], %i[lhs e], %i[rhs e]],
    "if" => ["ite", %i[cond e], %i[then e], %i[else e]], "seq" => ["seq", %i[first e], %i[second e]],
    "call" => ["call", %i[name s], %i[args es]], "puts" => ["puts", %i[args es]], "p" => ["pOut", %i[args es]],
    "print" => ["printOut", %i[args es]], "while" => ["whileLoop", %i[cond e], %i[body e]],
    "do_while" => ["doWhile", %i[body e], %i[cond e]], "str" => ["str", %i[v s]], "interp" => ["interp", %i[parts es]],
    "send" => ["send", %i[recv e], %i[name s], %i[args es]], "ivar" => ["ivar", %i[name s]],
    "ivar_set" => ["ivarSet", %i[name s], %i[value e]], "new" => ["new", %i[class s], %i[args es]],
    "array" => ["arr", %i[elems es]], "hash" => ["hash", %i[elems es]],
    "send_block" => ["sendBlock", %i[recv e], %i[name s], %i[args es], %i[params ss], %i[locals ss], %i[body e]],
    "yield" => ["yield", %i[args es]], "next" => ["next", %i[value e]], "break" => ["brk", %i[value e]],
    "return" => ["ret", %i[value e]],
    "call_block" => ["callBlock", %i[name s], %i[args es], %i[params ss], %i[locals ss], %i[body e]],
    "cvar" => ["cvar", %i[name s]], "cassign" => ["cassign", %i[name s], %i[value e]],
    "proc" => ["procLit", %i[lambda b], %i[params ss], %i[captures ss], %i[body e]],
    "call_proc" => ["callProc", %i[name s], %i[args es], %i[block e]],
    "send_proc" => ["sendProc", %i[recv e], %i[name s], %i[args es], %i[block e]],
    "float" => ["float", %i[m n], %i[e n]], "and" => ["andOp", %i[lhs e], %i[rhs e]], "or" => ["orOp", %i[lhs e], %i[rhs e]],
    "not" => ["notOp", %i[arg e]], "range" => ["range", %i[lo e], %i[hi e], %i[excl b]],
    "case" => ["caseWhen", %i[subject e], %i[arms pats], %i[bodies es]], "sym" => ["sym", %i[v s]],
    "const" => ["const", %i[name s]], "const_set" => ["constSet", %i[name s], %i[value e]],
    "masgn" => ["masgn", %i[targets ts], %i[values es]], "is_a" => ["isA", %i[recv e], %i[class s]],
    "raise_c" => ["raiseC", %i[class s], %i[msg e]], "raise_v" => ["raiseV", %i[value e]],
    "rescue" => ["rescue", %i[body e], %i[arms arms], %i[handlers es]],
    "rescue_ex" => ["rescueEx", %i[body e], %i[arms arms], %i[handlers es], %i[else else], %i[else has]],
    "ensure" => ["ensure", %i[body e], %i[ensure e]]
  }.freeze

  def lean(j)
    case j[:t]
    when "int" then j[:v].start_with?("-") ? ".int (#{j[:v]})" : ".int #{j[:v]}"
    when "true", "false" then ".bool #{j[:t]}"
    when "nil", "self", "retry" then ".#{j[:t]}"
    when "block_given" then ".blockGiven"
    else
      ctor, *fields = LEAN.fetch(j[:t]) { raise "site: JSON の #{j[:t]} を Lean の項にできない" }
      ".#{ctor} " + fields.map { |k, kind| arg(j[k], kind) }.join(" ")
    end
  end

  def arg(v, kind)
    case kind
    when :e then paren(lean(v))
    when :es then "[#{v.map { lean(_1) }.join(", ")}]"
    when :s then v.to_s.inspect
    when :ss then "[#{v.map(&:inspect).join(", ")}]"
    when :b then v.to_s
    when :n then v.to_s.start_with?("-") ? "(#{v})" : v.to_s
    when :op then ".#{OPS.fetch(v)}"
    when :ts then "[#{v.map { |t| t[:t] == "ivar" ? ".ivar #{t[:name].inspect}" : ".#{t[:t]} #{t[:name].inspect}" }.join(", ")}]"
    when :pats then "[#{v.map { |ps| "[#{ps.map { pat(_1) }.join(", ")}]" }.join(", ")}]"
    when :arms
      "[#{v.map { |a| "⟨#{a[:classes].inspect}, #{a[:var] ? "some (.#{a[:var][:t]} #{a[:var][:name].inspect})" : "none"}⟩" }.join(", ")}]"
    when :else then v.nil? ? ".nil" : paren(lean(v))
    when :has then (!v.nil?).to_s
    end
  end

  def pat(p)
    case p[:t]
    when "int" then ".int #{p[:v]}"
    when "str" then ".str #{p[:v].inspect}"
    when "sym" then ".sym #{p[:v].inspect}"
    when "range" then ".range #{p[:lo]} #{p[:hi]} #{p[:excl]}"
    else ".frange …"
    end
  end

  def paren(s) = s.include?(" ") && !s.start_with?("[") ? "(#{s})" : s

  # 翻訳の右辺を `⟦e⟧` の記法に寄せ、Lean の定義がある名前をソースにつなぐ
  def pretty_denote(rhs)
    s = Site.h(rhs).gsub(/denoteArgs call (\w+)/, '⟦\1⟧*').gsub(/denoteList call (\w+)/, '[⟦\1⟧]').gsub(/denote call (\w+)/, '⟦\1⟧')
    link_defs(s)
  end

  def link_defs(html)
    html.gsub(/(?<![\w.⟦&#])([A-Za-z][\w']*)/) do
      name = $1
      d = lean_defs[name] unless SKIP_LINK.include?(name)
      d ? %(<a class="def" href="#{Site.src_link(d[0], d[1])}">#{name}</a>) : name
    end
  end

  SKIP_LINK = %w[do let if then else fun pure call].freeze

  # eval の腕の右辺に出てくる、Lean に定義のある関数の名前（規則の \fn{…} の行き先）
  def eval_helpers(c)
    return [] unless c.eval_line

    body = lines_of("lean/SpinelSem/Eval.lean")[(c.eval_line - 1)..]
    arm = [body[0]] + body[1..].take_while { _1.start_with?("    ") }
    arm.join(" ").scan(/(?<![.\w])([a-z]\w*)\b/).flatten.uniq.select { lean_defs.key?(_1) } - %w[eval evalArgs runTop]
  end
end
