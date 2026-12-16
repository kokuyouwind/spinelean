# String#to_r（CRuby 4.0.4 の parse_rat。docs/decisions/2026-12-16-struct-string-more.md）
["123", "300/2", "-9.2", "-9.2e2", " 2 ", "21-Jun-09", "BWV 1079", "", "  ", "0.3", "1/3", "1_000", "1__000",
 "1_000.5_5", "0_.5", "1_.5", "1.0_e1", "1e/2", "1./2", ".5", "-.5e-1", "+7", "1e-3", "1E+3", "1e", "1e+",
 "_5", "0x1A", "00012", "0.000", "\t\n 4/6x", "6/-2", "6/+2", "2/4.0", "3.5/1.5", "1/2/3", "1e2/1e1"].each do |s|
  p [s, s.to_r]
end
begin
  "1/0".to_r
rescue ZeroDivisionError => e
  p e.message
end
begin
  "3/0.0".to_r
rescue ZeroDivisionError => e
  p e.message
end
t = +"5/"
t << "10"
p t.to_r
p "7".to_r + "1/2".to_r
