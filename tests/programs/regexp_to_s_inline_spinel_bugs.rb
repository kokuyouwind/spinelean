# spinel-bug: reports/2026-12-13-regexp-to-s-noncapture.md
# 中身の頭が (?i) などや、全体が (?i:…) の Regexp の to_s で、CRuby はそれをオプションに入れて外す（rb_reg_str_with_term）。
# Spinel は外さない（docs/decisions/2026-12-14-regexp-inline-options.md）
p(/(?i)ab/.to_s)
p [/(?i)/.to_s, /(?m-i)(?x)a/.to_s, /(?i-m:a)/.to_s, /(?x: a )/.to_s]
# 外さない形（終わりが `)` でない・先読み・内側が読めない）は CRuby も外さない
p [/(?i:a)b/.to_s, /(?i)(?=a)/.to_s, /(?i:a)|(?m:b)/.to_s]
