# キーにした後で書き換えた Array（docs/decisions/2026-12-20-array-keys.md）。CRuby はキーを入れたときの hash を覚えているので、
# 書き換えた後は、いまの中身でも前の中身でも探せない（rehash するまで）。
# 先に別のキーを9個入れておく。CRuby は組が8個までの Hash では hash の下位1バイトしか比べないので、
# 256 回に1回ほど、書き換えた後の中身で見つかってしまう。9個以上なら hash の全部を比べる。
a = [1]
h = {}
9.times { |i| h[i] = 0 }
h[a] = 1
p h[[1]]
a << 2
p h[[1]]
p h[[1, 2]]
p h
h[[1, 2]] = 5
p h.size
p h.values
