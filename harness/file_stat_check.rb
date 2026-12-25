# frozen_string_literal: true

# File.stat・権限・時刻・umask・リンクの読み方のランダムな差分テスト（docs/decisions/2026-12-25-file-stat.md）。
#
#   $CRUBY harness/file_stat_check.rb [--seed N] [--count N]
#
# 時刻・番号・持ち主は、CRuby が答えた値を記録して（harness/random_record.rb）意味論に渡すので、そのまま出力する。

require_relative "file_found"
require_relative "random_compare"

seed = 1
count = 120
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/file_stat_check.rb [--seed N] [--count N]"
  end
end

class FileStatProgram
  NAMES = %w[a b d l m d/x].freeze
  MODES = %w[0644 0600 0666 0755 0640 0604 0700 0444].freeze

  def initialize(rng)
    @rng = rng
    # シンボリックリンクのあるプログラムとないプログラムで、入る定義が違う
    @links = rng.rand < 0.6
  end

  def source
    <<~RUBY
      require "tmpdir"
      def t
        yield
      rescue SystemCallError, IOError => e
        e.class
      end
      #{"File.umask(#{pick(%w[022 027 077 002])})\n" if @rng.rand < 0.5}Dir.mktmpdir do |top|
        File.write(File.join(top, "a"), #{text})
        #{pick(["File.write(File.join(top, \"b\"), \"b\", perm: #{mode})", "Dir.mkdir(File.join(top, \"b\"), #{mode})", "File.open(File.join(top, \"b\"), \"w\", #{mode}) { |f| f << \"four\" }"])}
        Dir.mkdir(File.join(top, "d"))
      #{Array.new(16 + @rng.rand(10)) { "  #{step}" }.join("\n")}
      end
    RUBY
  end

  private

  def step
    case @rng.rand
    when 0...0.4 then change
    when 0.4...0.55 then "x = #{at}\n  p t { File.open(x#{", \"r+\"" if @rng.rand < 0.6}) { |f| #{Array.new(3) { handle }.join("; ")} } unless File.directory?(x) }"
    when 0.55...0.65 then "s = t { File.#{pick(%w[stat lstat])}(#{at}) }\n  #{change}\n  p t { s == File.stat(#{at}) } if s.is_a?(File::Stat)\n  p [#{Array.new(3) { reader("s") }.join(", ")}] if s.is_a?(File::Stat)"
    else ask
    end
  end

  # 対象外で止まる使い方（ディレクトリを開く・リンクの名前を変える、など）は、たまにだけ試す
  def change
    x = [
      "File.write(x, #{text}#{pick(["", ", perm: #{mode}", ", mode: \"a\"", ""])}) unless File.directory?(x)", "File.read(x).size unless File.directory?(x)", "File.chmod(#{mode}, x)",
      "File.utime(#{time}, #{time}, x) unless File.directory?(x)", "File.rename(x, y) unless #{unmovable}", "File.truncate(x, #{@rng.rand(5)}) unless File.directory?(x)",
      "File.link(x, y) unless #{unmovable}", "File.delete(x) unless File.directory?(x)", "Dir.mkdir(x, #{mode}) unless File.exist?(x)#{" || File.symlink?(x)" if @links}",
      "Dir.rmdir(x) if File.directory?(x)#{" && !File.symlink?(x)" if @links}", "File.umask", "File.umask(#{pick(%w[022 027 077])})"
    ]
    # 指す先は前に並ぶ名前だけにして、輪を作らない
    if @links
      x += [["a", %w[b l m]], ["d", %w[l m]], ["nowhere", %w[l m]], ["l", %w[m]], ["../a", ["d/x"]]].map { |to, names| "File.symlink(#{to.inspect}, File.join(top, #{pick(names).inspect}))" }
      x << "File.lutime(#{time}, #{time}, x)#{" if File.symlink?(x)" if @rng.rand < 0.8}"
    end
    "x = #{at}\n  y = #{at}\n  p t { #{@rng.rand < 0.97 ? pick(x) : pick(x).sub(/ (?:unless|if) .*/, "")} }"
  end

  def unmovable = %w[x y].map { |z| "File.directory?(#{z})#{" || File.symlink?(#{z})" if @links}" }.join(" || ")

  def handle
    pick(["p f.stat.size", "p f.mtime.to_i, f.atime.nsec, f.ctime.to_i", "f.read(1)", "f.write(\"zz\")", "f.flush", "p f.stat.mode.to_s(8)", "f.chmod(#{mode})", "p f.stat.nlink", "p f.size", "f.truncate(2)", "p f.lstat.ftype", "p f.stat.ino == File.stat(#{at}).ino"])
  end

  def ask
    m = pick(%w[exist? file? directory? size size? zero? ftype readable? writable? executable? world_readable? world_writable? owned? grpowned? setuid? setgid? sticky? symlink? pipe? socket? blockdev? chardev?])
    pick(["p t { File.#{m}(#{at}) }", "p t { FileTest.#{m == "ftype" ? "exist?" : m}(#{at}) }", "p t { File.#{pick(%w[mtime atime ctime])}(#{at}).#{pick(%w[to_i nsec])} }", "p t { File.identical?(#{at}, #{at}) }",
          *Array.new(3) { "p t { #{reader("File.#{pick(%w[stat lstat])}(#{at})")} }" }, "p t { File.stat(#{at}).ino == File.stat(#{at}).ino }", "p t { File.mtime(#{at}) <=> File.mtime(#{at}) }",
          "p t { File.stat(#{at}) <=> File.stat(#{at}) }", *(["p t { File.readlink(#{at}).size }"] if @links)])
  end

  def reader(x)
    "#{x}.#{pick(["mode.to_s(8)", "mode & 0777", "size", "size?", "zero?", "file?", "directory?", "symlink?", "ftype", "nlink", "uid", "gid", "dev", "ino", "blksize", "blocks", "mtime.to_i", "mtime.nsec", "atime.nsec",
                  "ctime.to_i", "readable?", "writable?", "executable?", "world_readable?", "world_writable?", "owned?", "sticky?", "pipe?"])}"
  end

  def at = "File.join(top, #{pick(NAMES).inspect})"
  def time = pick(["1000000000", "5", "Time.at(1700000000, 123456789, :nsec)", "Time.at(3)"])
  def text = pick(['""', '"hello"', '"x\n"', '"é"'])
  def mode = pick(MODES)
  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("file-stat-check", seed, Array.new(count) { FileStatProgram.new(rng).source } + FILE_FOUND, fresh: true, read_all: true)
