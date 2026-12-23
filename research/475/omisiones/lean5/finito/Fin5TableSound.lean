import Fin5Book
import Fin5Coverage

namespace Graham.Fin5.Wide

theorem target_eq (p : Nat) : target p = ways p 5 := by
  simp [target,ways,Nat.descFactorial_succ,Nat.factorial]

theorem Table.complete {p : Nat} {C : List Int} (tab : Table p) (h : Size p)
    (pr : IsPrime p) (gates : Solves p) (canon : Canonical p C) (len : C.length=5) :
    GrahamFor p C := by
  obtain ⟨_,_,_,seg,ex,cover⟩ := tab
  exact finish h pr gates seg (ex h) (by rw [←target_eq,cover]) canon len

#print axioms Table.complete
end Graham.Fin5.Wide
