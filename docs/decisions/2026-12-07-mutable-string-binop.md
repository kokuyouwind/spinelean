# 書き換えできる String の `"a" == s`・`"a" + s`・`s * 3`（2026-12-07）

[書き換えできる String](2026-12-07-mutable-string.md) では、`binopO` が中身を読むのを「左辺が書き換えできる String で右辺が文字列か String」
に絞り、`"a" == s`・`"a" + s`・`s * 3` は意味論の対象外（`strRefPure`）にしていた。`binop` の補題の多くが片方の辺を任意の値のまま
`evalBinOp` と同じだと述べ、`simp only` の中で使われていたため。ユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、
この2つを入れる。

## 変更

`binopO` に2つの場合を足した。

- 左辺が書き換えできる String（`.ref "String" a`）で右辺が Integer: 左辺の中身を読んで `evalBinOp`（`s * 3`。`s + 3` は TypeError、
  `s == 3` は false になる。これまでは対象外だった）
- 左辺が文字列の値 `.str t` で右辺が書き換えできる String: 右辺の中身を読んで `evalBinOp`（`"a" == s`・`"a" != s`・`"a" + s`）

`strValRef` と `strRefPure` は、ヒープを読まない計算（`countEqE`・`case s when "a"` など）が参照を断るために残す。

## 補題への影響

次の補題の右辺を `strDeref st.heap` つきにした（値が `.int`・`.str` などの形なら `strDeref_*` で元の形に戻る。`rubym` に入っている）:
`binop_str`（右辺 `b`）、`binop_r_int`（左辺 `a`）。`binop_run` は自動で示す前提 `hs : ∀ x, a ≠ .str x` を足した。
使っていた仕様の `simp only` には `strDeref_int`・`strDeref_str` などを足した。凍結した定理は `binopO` の場合分けに依らない。

## 入れなかったもの

`s % x`・`s * x`（x が Integer 以外）・`1 == s` のような左辺が文字列でない値と書き換えできる String の演算。
