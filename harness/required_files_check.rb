# frozen_string_literal: true

# `require_relative` のファイルを1つの文面にする書き換え（harness/required_files.rb）の差分テスト（make check の required-files-check）。
#
#   $CRUBY harness/required_files_check.rb [--seed N] [--count N] [FILE.rb ...]
#
# 2〜4個のファイルに分かれたプログラムを乱数で作り、CRuby で動かした結果と、つなげた文面を CRuby で動かした結果、読めるものは意味論の結果を比べる。
# 局所変数の名前の重なり・`private`・`$~`・`return` など、つなげると結果が変わるものも混ぜ、書き換えずに残すことを確かめる。
# ファイルを渡すと、乱数の代わりにそのファイルを調べる。何も渡さなければ、tests/programs の複数ファイルのプログラムも調べる

require "optparse"
require "tmpdir"
Encoding.default_external = Encoding::UTF_8
require_relative "runners"

module RequiredFilesCheck
  NAMES = %w[a b c].freeze
  WORDS = %w[x y n].freeze

  module_function

  # 1つのファイルの中身。deps は読み込めるファイルの名前
  def body(rng, name, deps)
    lines = []
    lines << "# frozen_string_literal: true" if rng.rand(4).zero?
    parts = Array.new(rng.rand(3..6)) { piece(rng, name) } + Array.new(deps.empty? ? 0 : rng.rand(1..3)) { load_line(rng, deps) }
    (lines + parts.shuffle(random: rng)).join("\n") + (rng.rand(5).zero? ? "" : "\n") + (rng.rand(20).zero? ? "\n__END__\nputs 1\n" : "")
  end

  def piece(rng, name)
    # ときどき、ほかのファイルと同じ名前にする
    w = "#{WORDS.sample(random: rng)}#{name if rng.rand(@risk) > 1}"
    k = rng.rand(1..9)
    plain = [
      "puts \"#{name}#{k}\"",
      "puts \"#{name}\#{$count}\"",
      "$count += #{k}",
      "def #{name}_#{w} = #{k} + $count",
      "#{name}_#{w}x = #{k}\nputs #{name}_#{w}x",
      "class Item\n  def #{w} = #{k}\nend",
      "module Tools#{name.upcase}\n  def self.v#{k} = \"#{w}\"\nend\nputs Tools#{name.upcase}.v#{k}",
      "class Item\n  def #{w}2 = \"#{name}\"\nend\nputs Item.new.#{w}2",
      "@total = (@total || 0) + #{k}\nputs @total",
      "#{w} = #{k}\nputs #{w} * 2",
      "[1, 2].each { |i| #{w} = i * #{k}; puts #{w} }",
      "s#{w} = \"#{w}\"\ns#{w} << \"!\" unless s#{w}.frozen?\nputs s#{w}",
      "puts __LINE__",
      "puts \"main #{name}\" if __FILE__ == $0",
      "if $PROGRAM_NAME == __FILE__\n  puts \"run #{name}\"\nend",
      "h#{w} = { \"#{w}\" => \"#{name}\" }\nputs h#{w}[\"#{w}\"]",
      "=begin\n# frozen_string_literal: true\n=end\nputs 0"
    ]
    risky = [
      "#{w} = 1 if false\np #{w}",
      "puts((#{w} rescue \"none\"))",
      "puts((#{w} rescue \"none\"))",
      "#{w} = #{k}",
      "private\ndef #{name}_h = 1",
      "\"ab\" =~ /b/\nputs $~.nil?",
      "puts $~.nil?",
      "puts $~.nil?",
      "\"ab\" =~ /b/",
      "return if $count > #{k}",
      "puts defined?(#{w}).inspect",
      "puts binding.local_variables.size",
      "puts File.basename(__FILE__)",
      "BEGIN { puts \"begin #{name}\" }",
      "puts <<~T\n  #{w}\n  # frozen_string_literal: true\nT"
    ]
    (rng.rand(@risk).zero? ? risky : plain).sample(random: rng)
  end

  def load_line(rng, deps)
    d = deps.sample(random: rng)
    call = ["require_relative \"lib/#{d}\"", "require_relative \"lib/#{d}\"", "require_relative \"lib/#{d}.rb\"", "require File.join(__dir__, \"lib\", \"#{d}\")", "require \"\#{__dir__}/lib/#{d}\"",
            "require File.expand_path(\"lib/#{d}\", __dir__)"].sample(random: rng)
    case rng.rand(13)
    when 0 then "#{call} if $count > #{rng.rand(9)}"
    when 1 then "if $count.odd?\n  #{call}\nelse\n  puts \"even\"\n  require_relative \"lib/#{deps.sample(random: rng)}\"\nend"
    when 2 then "begin\n  #{call}\nrescue LoadError\n  puts \"no\"\nend"
    when 3 then "#{call} unless $count.zero?"
    when 4 then "puts #{call}"
    when 5 then "#{call} # 読み込む"
    when 6 then "begin\n  #{call}\n  $count += 1\n  raise \"again\" if $count < 6\nrescue\n  #{["retry", "puts \"over\""].sample(random: rng)}\nend"
    when 7 then "#{call} #{%w[if unless].sample(random: rng)} __FILE__ == $0 || __LINE__ > #{rng.rand(4..12)}"
    when 8 then "#{call} #{%w[if unless].sample(random: rng)} (t#{d} = \"t\").frozen?"
    else call
    end
  end

  # [main のファイル, 書いたファイル]
  def write(rng, dir)
    # つなげると結果が変わるものを、どれくらい混ぜるか
    @risk = rng.rand(3).zero? ? 3 : 60
    FileUtils.mkdir_p(File.join(dir, "lib"))
    names = NAMES.take(rng.rand(1..3))
    names.each_with_index do |n, i|
      # lib の中のファイルから見た場所に直す。後ろのファイルを読み込めるが、ときどき輪になる
      deps = rng.rand(8).zero? ? names - [n] : names.drop(i + 1)
      File.write(File.join(dir, "lib", "#{n}.rb"), body(rng, n, rng.rand(2).zero? ? deps : []).gsub("lib/", "").gsub("__dir__, \"lib\", ", "__dir__, "))
    end
    File.write(File.join(dir, "main.rb"), "$count = #{rng.rand(5)}\nclass Item; end\n#{body(rng, "m", names).sub(/\A# frozen_string_literal: true\n/) { "" }}")
    if rng.rand(4).zero?
      path = File.join(dir, "main.rb")
      File.write(path, "# frozen_string_literal: true\n#{File.read(path)}")
    end
    File.join(dir, "main.rb")
  end

  def run(path)
    out, err, st = Open3.capture3({ "RUBYOPT" => nil }, "timeout", "10", CRUBY, "-W0", path)
    [out.b, st.exitstatus, exception_class(err)]
  end

  def left?(node)
    return true if node.is_a?(Prism::CallNode) && (node.name == :require_relative || node.name == :require && !node.arguments&.arguments&.first.is_a?(Prism::StringNode))

    node.compact_child_nodes.any? { left?(_1) }
  end

  # [:kept（書き換えない）・:same・:read（意味論でも同じ）・:stopped（意味論の対象外）, 違いの説明]
  def check(path, dir)
    text = RequiredFiles.read(path)
    return [:kept, nil] if text == File.read(path)

    want = run(path)
    # `__FILE__ == $0` と同じ名前で動かす
    one = File.join(dir, "one", File.basename(path))
    FileUtils.mkdir_p(File.dirname(one))
    File.write(one, text)
    # まだ読み込みが残っているものは、読む側が断る
    return [:left, nil] if left?(Prism.parse(text).value)

    got = run(one)

    return [:different, "#{path}\n--- つなげる前\n#{want.inspect}\n--- 後\n#{got.inspect}\n#{text}"] if got != want

    begin
      prog = SpinelAst.with_input(SpinelAst.program(text, path), ProgramInput.new)
    rescue SpinelAst::Unsupported
      return [:same, nil]
    end
    out, err, st = Open3.capture3("timeout", "20", LEAN_RUN, "cruby", stdin_data: JSON.generate(prog, max_nesting: 0))
    exc = exception_class(err)
    return [:stopped, nil] if %w[LeanOutOfModel LeanOutOfFuel].include?(exc) || st.exitstatus == 124
    return [:different, "#{path}（意味論）\n--- CRuby\n#{want.inspect}\n--- 意味論\n#{[out, exc].inspect}\n#{text}"] if [out.b, st.exitstatus, exc] != want

    [:read, nil]
  end

  # つなげた文面と同じ内容のふつうのファイルを先に書き換えても、つなげた文面の `File.read(__FILE__)` にその内容を渡さないか（渡すと実物と違う）。違いの説明か nil
  def reused(dir)
    path = File.join(dir, "reused.rb")
    File.write(path, "puts 1 if __FILE__ == $0\nputs File.read(__FILE__)\n")
    plain = "puts 1 if true\nputs File.read(__FILE__)\n"
    return "#{path}: ふつうのファイルの `File.read(__FILE__)` を書き換えない" if SourceRewrite.apply(plain) == plain

    text = RequiredFiles.read(path)
    return "#{path}: つなげた文面が思ったものと違う\n#{text}" if text != plain

    "#{path}: 先に書き換えた、同じ内容のファイルの答えを使い回した" if SourceRewrite.apply(text) != text
  end
end

opts = { seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

reused = nil
results = Dir.mktmpdir("required-files") do |dir|
  reused = RequiredFilesCheck.reused(dir) if ARGV.empty?
  jobs = Queue.new
  if ARGV.empty?
    opts[:count].times { |i| jobs << [RequiredFilesCheck.write(Random.new(opts[:seed] * 100_000 + i), File.join(dir, i.to_s)), File.join(dir, i.to_s)] }
    Dir[File.join(__dir__, "..", "tests", "programs", "*.rb")].sort.each { |f| jobs << [File.expand_path(f), File.join(dir, File.basename(f))] if File.read(f).match?(/^\s*require_relative/) }
  else
    ARGV.each_with_index { |f, i| jobs << [File.expand_path(f), File.join(dir, i.to_s)] }
  end
  jobs.close
  done = Queue.new
  Array.new(4) { Thread.new { while (job = jobs.pop) do done << RequiredFilesCheck.check(*job) end } }.each(&:join)
  Array.new(done.size) { done.pop }
end

bad = [*reused, *results.filter_map(&:last)]
puts bad.first(5)
n = results.map(&:first).tally
puts "required-files-check: #{results.size} 本のうち、つなげて動かした #{results.size - n[:kept].to_i - n[:left].to_i} 本（意味論でも一致 #{n[:read].to_i} 本、途中で対象外 #{n[:stopped].to_i} 本、読めない #{n[:same].to_i} 本）、" \
     "つなげずに残した #{n[:kept].to_i + n[:left].to_i} 本、違い #{bad.size}（seed #{opts[:seed]}）"
exit(bad.empty? ? 0 : 1)
