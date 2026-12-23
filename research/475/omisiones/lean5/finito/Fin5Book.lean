import Fin5Segment

/-! A table stores a checked segment and the optional extra orbit.
The five explicit divisions specialize the recurrence in Fin5Count. -/
namespace Graham.Fin5.Wide

def target (p : Nat) : Nat :=
  let f1 := p
  let f2 := (p-1)*f1
  let f3 := (p-2)*f2
  let f4 := (p-3)*f3
  let f5 := (p-4)*f4
  let y1 := f1/p - 1
  let y2 := f2/(2*p) - y1
  let y3 := f3/(6*p) - y2
  let y4 := f4/(24*p) - y3
  f5/(120*p) - y4

def Table (p : Nat) : Prop :=
  ∃ n high bonus, Segment p n 0 high ∧ (Size p → Special p bonus) ∧
    target p = n*(p-1)+bonus

variable {p n high : Nat}

theorem ordinaryTable (seg : Segment p n 0 high)
    (cover : target p = n*(p-1) := by decide +kernel) : Table p :=
  ⟨n,high,0,seg,fun _ => Or.inl rfl,cover⟩

theorem extendedTable (seg : Segment p n 0 high)
    (extra : Size p → Special p ((p-1)/5))
    (cover : target p = n*(p-1)+(p-1)/5 := by decide +kernel) : Table p :=
  ⟨n,high,(p-1)/5,seg,extra,cover⟩

#print axioms ordinaryTable
#print axioms extendedTable
end Graham.Fin5.Wide
