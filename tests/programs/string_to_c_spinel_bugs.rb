# String#to_c の、Spinel（固定版）が CRuby と違う形（docs/decisions/2026-12-16-string-to-c-sub-block.md）
# spinel-bug: reports/2026-12-16-string-to-c-parse.md
p "1-I".to_c
p "2j".to_c
p "1_000".to_c
p "1_2__3i".to_c
p "1.5e3".to_c
p "1e+".to_c
p "1/2".to_c
p "1.5/2".to_c
p "2/3+4/5i".to_c
p "1e2i".to_c
p "-0.0".to_c
p "9999999999999999999999".to_c
p "hello".to_c
p "1.5+2.5i".to_c
p "1@-".to_c
p "1_i".to_c
