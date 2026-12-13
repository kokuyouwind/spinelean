# spinel-bug: reports/2026-12-13-regexp-to-s-noncapture.md
# 中身が (?:…) の Regexp の to_s で、CRuby は外側の (?: と ) を外す（rb_reg_str_with_term）。Spinel は外さない
p(/(?:x|y)/.to_s)
p(/(?:ab)/.to_s)
