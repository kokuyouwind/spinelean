#!/usr/bin/env ruby
# frozen_string_literal: true

# run_spinel のコンパイル結果のキャッシュの検査（スレッドで足した段の記録: docs/decisions/2026-12-08-spinel-cache.md）。
#   1. 同じソース・同じ Spinel なら2回目はコンパイルせず、結果が同じ
#   2. ソースが変われば別の鍵になる
#   3. Spinel の実行ファイルの中身（版）が変われば鍵が変わり、古いキャッシュを使わない
#   4. コンパイルの失敗もキャッシュされ、同じ結果を返す
#   5. 同じプログラムと違うプログラムを並べて動かしても結果が正しく、書きかけが残らない
#   6. コンパイラが途中で止められた失敗はキャッシュに入れない
require "tmpdir"
ENV["SPINEL_CACHE_DIR"] = Dir.mktmpdir("spinel-cache-check")
ENV["SPINEL_CACHE"] = nil
require_relative "runners"

def check(ok, msg)
  puts "#{ok ? "ok  " : "FAIL"} #{msg}"
  abort unless ok
end

Dir.mktmpdir do |d|
  src = File.join(d, "a.rb")
  File.write(src, "puts 1 + 1\n")
  b = File.join(d, "b")
  FileUtils.mkdir_p(b)
  r1 = run_spinel(src, b)
  check(r1.stdout == "2\n", "初回のコンパイルと実行")
  key = spinel_cache_key(src, SPINEL)
  check(File.exist?(File.join(SPINEL_CACHE_DIR, key, "exe")), "実行ファイルがキャッシュに入る")
  # 2回目はコンパイラを呼ばない: ダミーの Spinel を渡さず、キャッシュの実行ファイルを壊して拾われたことを確かめる
  File.write(File.join(SPINEL_CACHE_DIR, key, "exe"), "#!/bin/sh\necho cached\n")
  File.chmod(0o755, File.join(SPINEL_CACHE_DIR, key, "exe"))
  r2 = run_spinel(src, b)
  check(r2.stdout == "cached\n", "同じ鍵ならキャッシュを使う")
  File.write(src, "puts 3\n")
  check(run_spinel(src, b).stdout == "3\n", "ソースが変われば作り直す")
  # 版が変わった Spinel（中身の違う実行ファイル）では鍵が変わる
  File.write(src, "puts 1 + 1\n")
  fake = File.join(d, "fake-spinel")
  File.write(fake, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo fake; exit 0; fi\nexe=; while [ $# -gt 0 ]; do [ \"$1\" = -o ] && exe=$2; shift; done\nprintf '#!/bin/sh\\necho fake\\n' > $exe; chmod +x $exe\n")
  File.chmod(0o755, fake)
  check(spinel_cache_key(src, fake) != key, "Spinel の中身が違えば鍵が違う")
  check(run_spinel(src, b, spinel: fake).stdout == "fake\n", "別の Spinel では古いキャッシュを使わない")
  # コンパイルの失敗
  File.write(src, "class\n")
  f1 = run_spinel(src, b)
  f2 = run_spinel(src, b)
  check(f1.exc.to_s.start_with?("SpinelCompileError") && f1.to_h == f2.to_h, "コンパイルの失敗も同じ結果でキャッシュされる")
  # 並べて動かす: 8 本のスレッドが、4つのプログラムを同じ順に（同じ鍵を同時に）コンパイルして動かす
  srcs = (0...4).map { |i| File.join(d, "par#{i}.rb").tap { |f| File.write(f, "puts #{100 + i}\n") } }
  outs = Array.new(8) { Thread.new { srcs.map { |f| run_spinel(f, b).stdout } } }.map(&:value)
  check(outs.uniq == [%W[100\n 101\n 102\n 103\n]], "同じ鍵を並べてコンパイルしても結果が正しい")
  check(Dir.glob(File.join(SPINEL_CACHE_DIR, "tmp-*")).empty?, "一時ディレクトリが残らない")
  # コンパイラが止められた
  killed = File.join(d, "killed-spinel")
  File.write(killed, "#!/bin/sh\n[ \"$1\" = --version ] && exit 0\necho 'gcc: fatal error: Killed signal terminated program cc1' >&2\nexit 1\n")
  File.chmod(0o755, killed)
  check(run_spinel(src, b, spinel: killed).exc.to_s.start_with?("SpinelCompileError") &&
        !File.exist?(File.join(SPINEL_CACHE_DIR, spinel_cache_key(src, killed))), "コンパイラが止められた失敗はキャッシュに入れない")
end
FileUtils.rm_rf(SPINEL_CACHE_DIR)
puts "spinel-cache-check: ok"
