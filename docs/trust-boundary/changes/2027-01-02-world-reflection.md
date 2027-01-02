# クラスの表の読み方で、クラスとメソッドの情報に答える（2027-01-02）

決定の記録は [docs/decisions/2027-01-02-world-reflection.md](../../decisions/2027-01-02-world-reflection.md)。

## 補題と定理

足していない。

## 主張の変更

なし。

## 意味論の範囲

どれもクラスの表を使う読み方だけ。

- メソッドの一覧、`parameters` と `arity`、`private_constant`、クラスの `freeze`、シングルトンクラスの表示、組み込みのメソッドの `instance_method`、
  `respond_to_missing?` のあるオブジェクトの `method`
- 名前の一覧の順が結果に出る形、組み込みのメソッドの `arity`・`parameters` は対象外

## 信頼する基盤

- `harness/world_reader.rb`: 名前の一覧の順によらない使い方を見分けて、印 `%any:` をつける。印のない一覧は、要素が2つ以上なら意味論が止める。`parameters` を呼ぶファイルでは、引数の種類と名前をメソッドの定義に付ける。
  `defined?(K::X)` を読む
