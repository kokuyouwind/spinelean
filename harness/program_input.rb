# frozen_string_literal: true

require "json"
require "shellwords"
require_relative "required_files"

# プログラムを起動したときの外の入力（docs/decisions/2026-12-23-stdin-env.md）。Lean の `ProgramInput`（lean/SpinelSem/Input.lean）と同じ形。
#   args  引数の列
#   stdin 標準入力の全体
#   zone  環境の時差（UTC からの秒の差。プログラムの間ずっと同じ）。nil なら、動かす側の時差のまま（Time を使わないプログラム）
#   env   環境変数（名前 => 値）。nil なら、動かす側の環境変数をそのまま受け継ぐ（ENV を使わないプログラム）
#   random 乱数を作る 0 以上の整数の列（docs/decisions/2026-12-25-random-input.md）。nil なら、意味論では決まった列 DRAWS を渡す。
#         CRuby と Spinel には渡せないので、比べるのは、どの列でも出力が同じになるプログラムだけ
#   clock  時計（`Time.now` と `Process.clock_gettime`）を読むたびに先頭から取り出す、ナノ秒の列（docs/decisions/2026-12-25-current-time-input.md）。
#         nil なら、意味論では決まった列 CLOCK を渡す。CRuby と Spinel には渡せない
#   ruby  `RUBY_ENGINE` などの文字列の配列（並びは RUBY。docs/decisions/2026-12-27-core-calls.md）。nil なら、意味論のモードに合わせて、CRuby か Spinel の値を渡す
#   address `obj.to_s` などに出る番地の決め方 `[b, k]`（docs/decisions/2026-12-28-object-methods.md）。nil なら、意味論では ADDRESS を渡す。CRuby と Spinel には渡せない
ProgramInput = Data.define(:args, :stdin, :env, :zone, :random, :clock, :ruby, :address) do
  def initialize(args: [], stdin: "", env: nil, zone: nil, random: nil, clock: nil, ruby: nil, address: nil) = super

  # テストプログラムに渡す入力の並び。先頭の 10 行の次の行ごとに1つで、行がなければ、何も渡さない1つだけ
  #   # argv: 3 -x 'a b'          引数だけ。書き方はシェルと同じ（docs/decisions/2026-12-23-argv-args.md）
  #   # input: {"zone": 32400}   環境の時差（docs/decisions/2026-12-25-time-zone-input.md）
  #   # input: {"random": [3, 1, 4]}   乱数を作る整数の列（意味論にだけ渡す）
  #   # input: {"clock": [1798761600000000000]}   時計を読んだときの、1970年からのナノ秒の列（意味論にだけ渡す）
  #   # input: {"ruby": ["jruby", "3.4.0"]}   RUBY_ENGINE・RUBY_VERSION など（意味論にだけ渡す）
  #   # input: {"address": [4096, 40]}   番地の決め方（意味論にだけ渡す）
  #   # input: {"stdin": "a\nb\n", "env": {"NAME": "x"}, "args": ["-n"]}    JSON。書かなかったものは空
  # ENV を使うプログラムは、書かなくても環境変数を空にして動かす（動かす側の環境変数で結果が変わらないように）
  def self.lines(src)
    text = File.read(src, encoding: "UTF-8")
    # 読み込むファイルの中で使うこともある
    whole = RequiredFiles.read(src).dup.force_encoding(Encoding::UTF_8)
    env = whole.match?(/\bENV\b/)
    none = new(env: env ? {} : nil, zone: whole.match?(/\bTime\b/) && !env ? 0 : nil)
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
  # 時差も、Time を使うものは UTC にそろえる
  def self.beside(path, env: :by_text)
    whole = RequiredFiles.read(path).b
    env = whole.match?(/\bENV\b/n) ? {} : nil if env == :by_text
    args, stdin = %w[args stdin].map { |k| File.exist?("#{path}.#{k}") ? File.read("#{path}.#{k}") : "" }
    new(args: args.split, stdin:, env:, zone: env.nil? && whole.match?(/\bTime\b/n) ? 0 : nil)
  end

  # CRuby と Spinel に、何も渡さないか
  def plain? = args.empty? && stdin.empty? && zone.to_i == 0 && (env.nil? || env.empty?)

  def none? = plain? && random.to_a.empty? && clock.to_a.empty? && ruby.to_a.empty? && address.to_a.empty?

  # プログラムが受け取る環境変数。CRuby は inspect の結果と、引数と入力の文字列の encoding をロケールで決めるので、UTF-8 にする
  # （docs/decisions/2026-12-23-locale-fixed.md）。ENV を使うプログラムに何も渡さないときだけは、`program` の定理と同じく本当に空にする
  def full_env = env && plain? ? {} : { "LC_ALL" => "C.UTF-8", **env.to_h }

  # 時差を伝える環境変数。夏時間のない POSIX の書き方で、符号は UTC からの差と逆になる
  def zone_env
    return {} if zone.nil?
    return { "TZ" => "UTC" } if zone == 0

    a = zone.abs
    h, m, s = a / 3600, a / 60 % 60, a % 60
    { "TZ" => format("<%s%02d%02d>%s%d:%02d:%02d", zone < 0 ? "-" : "+", h, m, zone < 0 ? "" : "-", h, m, s) }
  end

  # 知らせるときの表示。引数だけなら引数の列
  def label
    return args.inspect if with(args: []).none?

    [("args=#{args.inspect}" unless args.empty?), ("stdin=#{stdin.inspect}" unless stdin.empty?), ("env=#{env.inspect}" unless env.to_h.empty?), ("zone=#{zone}" unless zone.to_i == 0), ("random=#{random.inspect}" unless random.to_a.empty?), ("clock=#{clock.inspect}" unless clock.to_a.empty?), ("ruby=#{ruby.inspect}" unless ruby.to_a.empty?), ("address=#{address.inspect}" unless address.to_a.empty?)].compact.join(" ")
  end
end

# 渡さなかったときに意味論に渡す乱数の列。2つの列で出力が違うプログラムは、値で結果が変わるので、CRuby や Spinel とは比べられない
ProgramInput::DRAWS, ProgramInput::OTHER_DRAWS = [1, 2].map { |seed| Random.new(seed).then { |r| Array.new(2000) { r.rand(2**60) }.freeze } }

# 渡さなかったときに意味論に渡す時刻の列。少しずつ進む時計の2つの例で、出力が違うプログラムは比べられない
ProgramInput::CLOCK = Array.new(500) { |i| 1_800_000_000_123_456_789 + i * 1_000_003 }.freeze
ProgramInput::OTHER_CLOCK = Array.new(500) { |i| 1_812_345_678_987_654_321 + i * 2_345_679 }.freeze

# 渡さなかったときに意味論に渡す番地の決め方 `[b, k]`（ヒープの a 番目のオブジェクトの番地は `b + k * a`）。増える並びと減る並びの2つで、
# 出力が違うプログラムは、番地で結果が変わるので比べられない
ProgramInput::ADDRESS = [0x00007f3a10000040, 40].freeze
ProgramInput::OTHER_ADDRESS = [0x00007fc9e8f3b1a8, -56].freeze

# 意味論のモードごとの、RUBY_ENGINE・RUBY_VERSION・RUBY_PLATFORM・RUBY_DESCRIPTION・RUBY_ENGINE_VERSION・RUBY_PATCHLEVEL・RUBY_RELEASE_DATE・RUBY_COPYRIGHT・RUBY_REVISION。
# cruby はこのスクリプトを動かす CRuby、spinel は固定したコミットの Spinel の値、
# program は、何も渡さないときの定理の `program` に `spinel-sem lean-src` が渡す値（動かす機械で変わる残りは渡さない）
ProgramInput::RUBY = {
  "cruby" => [RUBY_ENGINE, RUBY_VERSION, RUBY_PLATFORM, RUBY_DESCRIPTION, RUBY_ENGINE_VERSION, RUBY_PATCHLEVEL.to_s, RUBY_RELEASE_DATE, RUBY_COPYRIGHT, RUBY_REVISION],
  "spinel" => ["spinel", "4.0.10", RUBY_PLATFORM, "spinel 4.0.10 (2026.11.29+11034 revision 3e1072e301) [#{RUBY_PLATFORM}]", "4.0.10", "0", "2026-11-19",
               "ruby - Copyright (C) 1993-2026 Yukihiro Matsumoto", "a704b7cd95a42cc0cf5f307137bf3aac0285b915"],
  "program" => %w[ruby 4.0.4]
}.freeze

# 意味論に渡す JSON の、まだ空の `$%ruby`（SpinelAst.with_input が、値を決めていないときに残す）に、モードの値を入れる
def ProgramInput.ruby_json(json, mode)
  json.sub('{"t":"const_set","name":"$%ruby","value":{"t":"array","elems":[]}}') do
    JSON.generate({ t: "const_set", name: "$%ruby", value: { t: "array", elems: ProgramInput::RUBY.fetch(mode).map { { t: "str", v: _1 } } } })
  end
end
