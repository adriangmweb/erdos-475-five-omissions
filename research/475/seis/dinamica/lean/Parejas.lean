import Sueltas
namespace Graham.Mirror

/-- La pareja de x tiene representante p − x en las listas canónicas. -/
def Paired (p : Nat) (B : List Int) := ∀ x ∈ B, (p:Int)-x ∈ B

def SplitFour (p : Nat) (C : List Int) :=
  ∃ T B : List Int, C.Perm (T++B) ∧ T.length ≤ 4 ∧ Paired p B

def loose (p : Nat) (C : List Int) :=
  C.filter (fun x => decide ((p:Int) - x ∉ C))

variable {p m k : Nat} {C T B : List Int} {x y : Int}

theorem left_ok (c : Canonical p (T++B)) : Canonical p T :=
  ⟨(List.nodup_append.mp c.1).1,fun x hx => c.2 x (List.mem_append.mpr (Or.inl hx))⟩

theorem right_ok (c : Canonical p (T++B)) : Canonical p B :=
  ⟨(List.nodup_append.mp c.1).2.1,fun x hx => c.2 x (List.mem_append.mpr (Or.inr hx))⟩

theorem Paired.balanced (sym : Paired (2*m+1) B) (c : Canonical (2*m+1) B)
    (cop : (2*m+1).Coprime k) : Balanced (B.map (f m k)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have inv := sym z hz
  have d := f_valid c cop
  have a := d.inside _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have incl : f m k (((2*m+1:Nat):Int)-z) ∈ B.map (f m k) := List.mem_map.mpr ⟨_,inv,rfl⟩
  have b := d.inside _ incl
  have cancel : modulo (2*m+1) (((2*m+1:Nat):Int)-z+z) = 0 := by
    simp [modulo]
  have e := pair_zero b a ((f_pair _ _ _ _).trans (f_zero _ _ cancel))
  exact e ▸ incl

theorem rigid (pr : IsPrime (2*m+1)) (c : Canonical (2*m+1) B) (sym : Paired (2*m+1) B) :
    GrahamFor (2*m+1) B := by
  have co := pr.coprime (a:=1) (by decide) pr.1
  exact undo pr co (symmetric (f_valid c co) (sym.balanced c co))

theorem Paired.zero (sym : Paired (2*m+1) B) (c : Canonical (2*m+1) B) :
    modulo (2*m+1) B.sum = 0 := by
  have co : (2*m+1).Coprime 1 := Nat.coprime_one_right _
  have z := even_sum (f_valid c co).simple (sym.balanced c co)
  have e := congrArg (modulo (2*m+1)) z
  have comp : modulo (2*m+1) ∘ f m 1 = scale (2*m+1) 1 := funext (f_mod _ _)
  rw [mod_sum,List.map_map,comp,←scale_sum] at e
  simpa [scale,modulo] using e

theorem Paired.scaled (sym : Paired (2*m+1) B) (c : Canonical (2*m+1) B)
    (cop : (2*m+1).Coprime k) : Paired (2*m+1) (B.map (scale (2*m+1) k)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have good := sym.balanced c cop _ (List.mem_map.mpr ⟨_,hz,rfl⟩)
  obtain ⟨y,hy,e⟩ := List.mem_map.mp good
  refine List.mem_map.mpr ⟨y,hy,?_⟩
  have neg := congrArg (modulo (2*m+1)) e
  rw [f_mod] at neg
  have n : modulo (2*m+1) (-(f m k z)) =
      modulo (2*m+1) (((2*m+1:Nat):Int)-scale (2*m+1) k z) := by
    rw [show -(f m k z) = 0 - (f m k z) by omega,←mod_diff,←mod_diff _ _ (scale _ _ z),f_mod]
    simp [modulo,scale]
  have r := scale_nonzero (p:=2*m+1) (by omega) cop (c.2 z hz)
  exact (neg.trans n).trans (normal (by omega))

theorem SplitFour.scaled (s : SplitFour (2*m+1) C) (c : Canonical (2*m+1) C)
    (cop : (2*m+1).Coprime k) : SplitFour (2*m+1) (C.map (scale (2*m+1) k)) := by
  obtain ⟨T,B,perm,len,sym⟩ := s
  have r := perm.map (scale (2*m+1) k)
  rw [List.map_append] at r
  exact ⟨_,_,r,by simpa using len,sym.scaled (right_ok (reorder c perm.symm)) cop⟩

end Graham.Mirror
