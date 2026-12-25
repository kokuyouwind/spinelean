# frozen_string_literal: true

require "json"
require "shellwords"

# プログラムを起動したときの外の入力（docs/decisions/2026-12-23-stdin-env.md）。Lean の `ProgramInput`（lean/SpinelSem/Input.lean）と同じ形。
#   args  引数の列
#   stdin 標準入力の全体
#   env   環境変数（名前 => 値）。nil なら、動かす側の環境変数をそのまま受け継ぐ（ENV を使わないプログラム）
ProgramInput = Data.define(:args, :stdin, :env) do
  def initialize(args: [], stdin: "", env: nil) = super

  # テストプログラムに渡す入力の並び。先頭の 10 行の次の行ごとに1つで、行がなければ、何も渡さない1つだけ
  #   # argv: 3 -x 'a b'          引数だけ。書き方はシェルと同じ（docs/decisions/2026-12-23-argv-args.md）
  #   # input: {"stdin": "a\nb\n", "env": {"NAME": "x"}, "args": ["-n"]}    JSON。書かなかったものは空
  # ENV を使うプログラムは、書かなくても環境変数を空にして動かす（動かす側の環境変数で結果が変わらないように）
  def self.lines(src)
    text = File.read(src, encoding: "UTF-8")
    none = new(env: text.match?(/\bENV\b/) ? {} : nil)
    given = text.lines.first(10).filter_map do |l|
      case l
      when /\A#\s*argv:(.*)/ then none.with(args: Shellwords.split($1))
      when /\A#\s*input:(.*)/ then none.with(**JSON.parse($1, symbolize_names: false).transform_keys(&:to_sym))
      end
    end
    given.empty? ? [none] : given
  end

  # Spinel のテストの入力。引数と標準入力は、同じ名前のファイル（`x.rb.args`・`x.rb.stdin`）にある
  # 環境変数は、env で決めないなら、上の lines と同じく ENV を使うものだけ空にする
  def self.beside(path, env: (File.binread(path).match?(/\bENV\b/n) ? {} : nil))
    args, stdin = %w[args stdin].map { |k| File.exist?("#{path}.#{k}") ? File.read("#{path}.#{k}") : "" }
    new(args: args.split, stdin:, env:)
  end

  def none? = args.empty? && stdin.empty? && (env.nil? || env.empty?)

  # プログラムが受け取る環境変数。CRuby は inspect の結果と、引数と入力の文字列の encoding をロケールで決めるので、UTF-8 にする
  # （docs/decisions/2026-12-23-locale-fixed.md）。ENV を使うプログラムに何も渡さないときだけは、`program` の定理と同じく本当に空にする
  def full_env = env && none? ? {} : { "LC_ALL" => "C.UTF-8", **env.to_h }

  # 知らせるときの表示。引数だけなら引数の列
  def label
    return args.inspect if stdin.empty? && env.to_h.empty?

    [("args=#{args.inspect}" unless args.empty?), ("stdin=#{stdin.inspect}" unless stdin.empty?), ("env=#{env.inspect}" unless env.to_h.empty?)].compact.join(" ")
  end
end
