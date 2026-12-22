# spinel-bug: reports/2026-12-23-charset-range-latin1.md
# 逆順の範囲の端が U+0080〜U+00FF のとき、CRuby のメッセージは範囲を書かない。Spinel は端の文字を1バイトにして書く
def t
  yield
rescue ArgumentError => e
  e.message
end
p t { "abc".count("é-a") }
p t { "abc".tr("ÿ-é", "x") }
