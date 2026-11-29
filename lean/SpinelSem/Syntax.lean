namespace SpinelSem

/-- 最初の骨組み用の最小の式。意味論は今後ここに足していく。 -/
inductive Expr where
  | int : Int → Expr
  | add : Expr → Expr → Expr
  deriving Repr

end SpinelSem
