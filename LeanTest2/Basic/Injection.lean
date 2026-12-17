structure Injection (A : Type u) (B : Type v) where
  compute : A → B
  cancel (x y : A) (h : compute x = compute y) : x = y
