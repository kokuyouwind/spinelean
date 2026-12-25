# frozen_string_literal: true

require "digest"
require "fileutils"
require "open3"

# 定理の対象のプログラムについて、`spinel-sem lean-…` の答えを .cache/sem に置いて使い回す（docs/decisions/2026-12-25-faster-reader.md）。
# 答えは、実行ファイルと引数と標準入力だけで決まる。実行ファイルを作り直したら、前の答えは捨てる。WARM=0 とリポジトリの外では使わない
module SemCache
  HOME = File.expand_path("../.cache/sem", __dir__)

  module_function

  # [stdout, stderr, 成功したか]
  def run(sem, *args, json)
    ask = -> { Open3.capture3(sem, *args, stdin_data: json).then { |out, err, st| [out, err, st.success?] } }
    return ask.call if ENV["WARM"] == "0" || !File.exist?(File.expand_path("../.git", __dir__))

    file = File.join(dir(sem), Digest::SHA256.hexdigest([*args, json].join("\0")))
    return Marshal.load(File.binread(file)) if File.exist?(file)

    ask.call.tap do |answer|
      File.binwrite("#{file}.#{$$}", Marshal.dump(answer))
      File.rename("#{file}.#{$$}", file)
    end
  end

  def dir(sem)
    st = File.stat(sem)
    name = Digest::SHA256.hexdigest([File.realpath(sem), st.size, st.mtime.to_r, st.ino].join("\0"))
    File.join(HOME, name).tap do |d|
      next if Dir.exist?(d)

      FileUtils.mkdir_p(d)
      (Dir.children(HOME) - [name]).each { FileUtils.rm_rf(File.join(HOME, _1)) }
    end
  end
end
