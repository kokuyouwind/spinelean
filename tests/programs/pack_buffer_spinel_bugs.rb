# pack が途中で例外になっても、buffer: にはそこまでの分が残る（docs/decisions/2026-12-24-keyword-box.md）
# spinel-bug: reports/2026-12-24-pack-buffer-partial.md
# Spinel は、例外になったときに buffer を呼ぶ前のままにする
buffer = +"ab"
begin
  [1].pack("CC", buffer: buffer)
rescue ArgumentError => e
  puts e.message
end
p buffer.bytes
