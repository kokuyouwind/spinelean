# 配列の each_slice の区切りを受け手の大きさで抑え、満ちていない最後の区切りで終える（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-inner-add.md で、Hash の `each_slice` の区切りの大きさを CRuby の `limit_by_enum_size`
に合わせた。そのとき次の候補に残したのが、配列の `each_slice` も同じこと（CRuby の `Array` は `each_slice` を持たず、
`Enumerable#each_slice` を使う）と、満ちていない最後の区切りで受け手に書く形だった。

CRuby の `enum_each_slice`（enum.c）は次のように動く。

1. 区切りの大きさ `n` を、受け手の `size` が `n` より小さければその数にする（`limit_by_enum_size`）
2. `each` で要素を集め、`n` 個たまるたびにブロックを呼ぶ。`Array#each` は毎回いまの長さを読み直すので、ブロックが足した要素も回る
3. `each` が終わってから、残りがあれば満ちていない最後の区切りでブロックを呼ぶ。このブロックが足した要素はもう回らない

## 見つけた意味論の誤り（直した）

意味論の組み込みの `Array#each_slice`（`eachSliceO`）は、`i` 回目の区切りを「いまの配列の `i * n` 番目から `n` 個」とし、
`i * n` がいまの長さより小さいあいだ回していた。ブロックが配列を書き換えなければ CRuby と同じだが、伸ばすと2つの点で違った。

- `[1, 2].each_slice(5) { |s| a << 9 if a.size < 4 }`: CRuby は区切りの大きさを 2 にするので `[1, 2]` の後に `[9]` も渡す。
  意味論は `[1, 2]` だけ
- `[1, 2, 3].each_slice(2)` で `[3]` のブロックが要素を2つ足す: CRuby はそこで終わる。意味論は `[0]` も渡していた

## 決めたこと

- `sliceCap a k st`: 呼んだ時点の配列の長さが `k` より小さく 0 より大きければその長さ、そうでなければ `k`。`eachSliceO` は
  この大きさで回す（Hash の `hashSliceLimitE` と同じ。長さ 0 のときは区切りがないので抑えなくても同じ）
- `sliceBlk` に受け手 `recv` を渡し、区切りが大きさに満たなければ、ブロックが成功したあと `break` と同じ形（`.brk recv`）で
  繰り返しを終える。外の `catchBrkO` が受け手を返すので、`each_slice` の値は変わらない。利用者の `break` と同じ道を通るが、
  どちらもその場の `catchBrkO` で受けて外には出ない
- `blockLoop` の次の要素の関数（`sliceNext`）を状態つきにする案もあったが、渡した区切りが満ちていたかはヒープに残らないので、
  区切りの側で終える形にした
- 既存の補題: `each_slice_inv`・`each_slice_stops` は主張を変えずに証明し直した。配列を書き換えないときは、抑えた大きさでも
  区切りの数と中身が同じ（`sliceCap_spec`）で、満ちていない区切りは最後の1つだけだから。`blockLoop` の段の
  `blockLoop_slice_inv`・`blockLoop_slice_stops` は `sliceBlk` の引数が変わって同じ形では言えないので、`catchBrkO` を通した
  `sliceLoop_stops` と `eachSliceO_stops` に置き換えた
- ブロックが配列を伸ばす形の補題 `sliceLoop_grow`・`eachSliceO_grow`（満ちた区切りだけが続く形）と、要素1つの配列の大きさ
  `sliceCap_single`。仕様の例は `repeat_first(xs, k, m)`（`xs.each_slice(k) { |s| xs << s[0] if xs.size < m }`）で、
  要素1つの配列なら `m` 個まで伸びる（以前の意味論では要素2つで止まっていた）

## Spinel との差

Spinel は以前の意味論と同じ動き（大きさを抑えず、満ちていない区切りのあとも回す）をする。T10（反復の最中のコレクションの
書き換え）の下書き `reports/2026-12-10-array-slice-grow.md` を足し、テストに `# spinel-bug:` を付けた。

## 次の候補

- 満ちていない最後の区切りで受け手の Hash に書く形（Hash の外の約束に「数を戻したあとの最後の区切りでは受け手を書いてよい」を足す）
- 既にあるキーの書き換え（例外にならず、まだ渡していない組の値が変わる）
- Range・Enumerator の each_slice は書き換えられない／Enumerable 本体なので変更不要だが、`each_cons` の配列版（Enumerable 本体）で
  ブロックが配列を伸ばす形の仕様
