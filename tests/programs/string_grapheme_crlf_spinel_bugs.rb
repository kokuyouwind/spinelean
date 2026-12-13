# spinel-bug: reports/2026-12-13-str-grapheme-crlf.md
# Spinel は "\r\n" を2つの書記素に分ける（CRuby は1つ）
p "a\r\nb".grapheme_clusters
"\r\n".each_grapheme_cluster { |c| p c }
