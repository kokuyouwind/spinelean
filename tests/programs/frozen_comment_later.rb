# frozen_string_literal: true
# 効くのは先頭の印だけ。説明の中の frozen_string_literal: false は、リテラルの凍結を変えない
# frozen_string_literal: true
s = "bar"
p s.frozen?
u = +s
u << "x"
p s, u
begin
  s << "y"
rescue FrozenError => e
  p e.class
end
