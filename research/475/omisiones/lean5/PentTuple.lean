namespace Graham.Pent

/-- An ordered quintuple of integers. -/
structure V5 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
deriving BEq, DecidableEq, Repr, Inhabited

def V5.toList (z : V5) := [z.a,z.b,z.c,z.d,z.e]

def V5.dot (u z : V5) :=
  u.a*z.a + u.b*z.b + u.c*z.c + u.d*z.d + u.e*z.e

end Graham.Pent
