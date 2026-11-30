# known-diff: spinel-to_i-0d-prefix
# lean-out-of-model: spinel
# CRuby は "0d12".to_i の 0d を10進の接頭辞として読む（12）。Spinel は 0 を返す。
# Spinel モードの意味論は 0d で始まる文字列の to_i を対象外にする
puts "0d".to_i
puts "0d_12".to_i
puts "0d12".to_i
