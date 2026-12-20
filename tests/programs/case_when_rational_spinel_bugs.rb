# case/when の主語が Rational・Complex（`pat === v` は CRuby では `v == pat`。docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）
# spinel-bug: reports/2026-12-20-case-when-rational-subject.md
# Spinel は生成した C のコンパイルで失敗する（sp_Rational と整数・文字列を == で比べる）。`Integer#===` に Complex を渡すと
# NoMethodError にもなる。意味論は CRuby に合わせる
case Rational(3, 1)
when 3 then p :three
else p :other
end
case Rational(1, 2)
when "a", :b then p :str
when 1 then p :one
else p :none
end
case Complex(2, 0)
when 2 then p :two
end
p(2 === Complex(2, 0))
p(2 === Complex(2, 1))
