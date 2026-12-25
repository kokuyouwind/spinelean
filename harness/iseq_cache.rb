# frozen_string_literal: true

require "digest"
require "fileutils"

# harness/ のファイルをコンパイルした結果を .cache/iseq に置いて使い回す（docs/decisions/2026-12-25-faster-reader.md）。読む側だけで 270 万文字あり、
# 検査を1つ始めるたびにコンパイルすると 0.4 秒かかる。鍵は Ruby の版とファイルの中身なので、変えたファイルは作り直される。
# リポジトリの中だけで働き、gem として入れたときは何もしない。ISEQ_CACHE=0 で使わない
module IseqCache
  HOME = "#{__dir__}/"
  DIR = File.expand_path("../.cache/iseq", __dir__)

  def load_iseq(path)
    return super unless path.start_with?(HOME)

    key = Digest::SHA256.digest([RUBY_DESCRIPTION, path, File.binread(path)].join("\0"))
    file = File.join(DIR, path.delete_prefix(HOME).tr("/", "+"))
    kept = File.binread(file) if File.exist?(file)
    return RubyVM::InstructionSequence.load_from_binary(kept.byteslice(key.bytesize..)) if kept&.start_with?(key)

    RubyVM::InstructionSequence.compile_file(path).tap do |iseq|
      File.binwrite("#{file}.#{$$}", key + iseq.to_binary)
      File.rename("#{file}.#{$$}", file)
    end
  rescue SystemCallError, SyntaxError, RuntimeError
    nil
  end
end

if ENV["ISEQ_CACHE"] != "0" && File.exist?(File.expand_path("../.git", __dir__))
  FileUtils.mkdir_p(IseqCache::DIR)
  # load_iseq を持つほかのもの（bootsnap など）があれば、harness/ の外はそちらに任せる
  RubyVM::InstructionSequence.singleton_class.define_method(:load_iseq) { |_| nil } unless RubyVM::InstructionSequence.respond_to?(:load_iseq)
  RubyVM::InstructionSequence.singleton_class.prepend(IseqCache)
end
