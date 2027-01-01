# frozen_string_literal: true

# ディレクトリを開いて読むもの・Dir.glob・File.fnmatch・Dir.chdir の読み方のランダムな差分テスト（docs/decisions/2026-12-25-directories.md）。
#
#   $CRUBY harness/directory_check.rb [--seed N] [--count N]
#
# どのプログラムも、一時ディレクトリの中に木を作ってから調べる。順がファイルシステムで決まるものは、並べ替えて出すか、数だけを出す
# （意味論は2通りの順で動かし、出力が違えば不一致になる）。

require_relative "random_compare"

seed = 1
count = 120
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/directory_check.rb [--seed N] [--count N]"
  end
end

class DirectoryProgram
  NAMES = [*%w[a b c ab a.rb b.rb x.txt .h a-b A é a*b], "[z"].freeze
  PARTS = ["*", "**", "?", "a", "b", "*.rb", "[ab]*", "[!a]*", "[a-c]", "{a,b}", "{a,b*}.rb", "{,a}*", ".*", "a\\*b", "[^b]", "[]a]", "\\a", "c", "{a,{b,c}}", "é*", ".", "[", "a{", "x.{txt,rb}", "*b", "a*b*"].freeze
  FLAGS = ["0", "File::FNM_DOTMATCH", "File::FNM_NOESCAPE", "File::FNM_CASEFOLD", "File::FNM_DOTMATCH | File::FNM_NOESCAPE", "4", "2", "1.5", "nil"].freeze
  MATCH_FLAGS = [*FLAGS, "File::FNM_PATHNAME", "File::FNM_PATHNAME | File::FNM_DOTMATCH", "File::FNM_EXTGLOB", "File::FNM_CASEFOLD | File::FNM_PATHNAME", "File::FNM_EXTGLOB | File::FNM_PATHNAME"].freeze

  def initialize(rng) = @rng = rng

  def source
    @dirs = []
    @files = []
    grow("", 0)
    body = @rng.rand < 0.35 ? opened : searches
    <<~RUBY
      require "tmpdir"
      def t
        yield
      rescue StandardError => e
        [e.class, e.message]
      end
      Dir.mktmpdir do |top|
      #{@dirs.map { |d| "  Dir.mkdir(File.join(top, #{d.inspect}))\n" }.join}#{@files.map { |f| "  File.write(File.join(top, #{f.inspect}), \"\")\n" }.join}  Dir.chdir(top) do
      #{body.map { |x| "    #{x}\n" }.join}  end
      end
    RUBY
  end

  private

  def grow(at, depth)
    NAMES.sample(depth.zero? ? 3 + @rng.rand(4) : @rng.rand(4), random: @rng).each do |n|
      name = "#{at}#{n}"
      if depth < 2 && @rng.rand < 0.45
        @dirs << name
        grow("#{name}/", depth + 1)
      else
        @files << name
      end
    end
  end

  def pattern
    x = Array.new(1 + @rng.rand(3)) { pick(PARTS) }.join("/")
    x = "**/#{x}" if @rng.rand < 0.25
    x = "#{x}/" if @rng.rand < 0.12
    x = "{#{x},#{pick(PARTS)}}" if @rng.rand < 0.1
    x.inspect
  end

  def searches
    Array.new(12) do
      r = @rng.rand
      if r < 0.4 then "p t { Dir.glob(#{pattern}) }"
      elsif r < 0.5 then "p t { Dir.glob(#{pattern}, #{pick(FLAGS)}) }"
      elsif r < 0.58 then "p t { Dir.glob(#{pattern}, flags: #{pick(FLAGS)}, base: #{base}) }"
      elsif r < 0.64 then "p t { Dir[#{pattern}, #{pattern}] }"
      elsif r < 0.69 then "p t { Dir.glob([#{pattern}, #{pattern}], base: #{base}) }"
      elsif r < 0.74 then "p t { Dir.glob(#{pattern}, sort: false).size }"
      elsif r < 0.78 then "p t { Dir.glob(File.join(top, #{pattern})).map { |x| x.delete_prefix(top) } }"
      else "p t { File.fnmatch(#{pattern}, #{[*@dirs, *@files, *NAMES, "a/.h/b", "a/b/c.rb", ".h/a"].sample(random: @rng).inspect}#{", #{pick(MATCH_FLAGS)}" if @rng.rand < 0.7}) }"
      end
    end
  end

  # `include?` が止まる位置は並ぶ順で変わるので、後の `read` のために頭へ戻す
  def opened
    at = base
    ["d = Dir.open(#{@dirs.empty? ? '"."' : pick(@dirs).inspect})"] + Array.new(10) do
      pick(["p t { d.children.sort }", "p t { d.read.class }", "p t { d.each { |x| x }.equal?(d) }", "xs = []\n    t { d.each { |x| xs << x } }\n    p xs.sort", "p t { d.rewind.equal?(d) }", "p t { d.each { |x| break x.class } }",
            "p t { d.path }", "p t { d.inspect }", "p t { d.close }", "p t { d.sort }", "p t { [d.include?(\"a\"), d.rewind.equal?(d)] }", "p t { d.count }", "p t { d.map { |x| x.size }.sum }", "p t { d.each_child { |x| x }.equal?(d) }",
            "p t { Dir.entries(#{at}).sort }", "p t { Dir.children(#{at}).sort }", "p t { Dir.foreach(#{at}).sort }", "p t { Dir.each_child(#{at}).to_a.size }", "p t { Dir.foreach(#{at}) { |x| x } }",
            "p t { Dir.open(#{at}) { |x| x.children.size } }", "p t { Dir.chdir(#{at}) { Dir.glob(\"*\") } }", "p t { Dir.empty?(#{at}) }", "p t { Dir.exist?(#{at}) }", "p t { Dir.chdir(#{at}) { |x| x } }",
            "p t { Dir.children(#{at}, encoding: \"BINARY\").map { |x| x.encoding }.uniq }", "p t { Dir.glob(\"*\", base: d) }", "p t { File.exist?(\"a/../b\") }", "p t { Dir.new(#{at}).read.nil? }"])
    end
  end

  def base = ([*@dirs, *@dirs, "nope", "."] + @files.first(1)).sample(random: @rng).inspect
  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("directory-check", seed, Array.new(count) { DirectoryProgram.new(rng).source }, fresh: true, read_all: true)
