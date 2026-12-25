# known-diff: US-ASCII の String にも Spinel は :turkic を効かせる（Spinel は US-ASCII を持たない）
# lean-out-of-model: cruby
# UTF-8 とも US-ASCII とも言い切れない ASCII だけの String の :turkic は、CRuby モードで対象外
puts "iI".upcase(:turkic)
puts :iI.to_s.upcase(:turkic)
