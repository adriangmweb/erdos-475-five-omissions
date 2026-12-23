import CuatroLibres

/-! Three consecutive-pair contractions. The auxiliary sum c+d must
be consumed before it is restored. The only required disjointness
concerns the six original edges, never the translated partial sums. -/
namespace Graham.Pent
open Mirror

variable {m : Nat} {D : List Int} {a b c d e j : Int}

theorem three_merges
    (start : Good m [a+b,j+e] D)
    (ab : Touch a b D) (je : Touch j e D) (cd : Touch c d D)
    (aux : j = c+d) (sep : [a,b,j,e,c,d].Nodup) :
    ∃ E, Good m [a,b,c,d,e] E := by
  obtain ⟨U,first,keep⟩ := start.merge ab
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at sep
  have next := keep j e (by grind) (by grind) (by grind) (by grind) je
  have later := keep c d (by grind) (by grind) (by grind) (by grind) cd
  have prepare : Good m [j+e,a,b] U := first.change (List.perm_append_comm (l₁:=[j+e]) (l₂:=[a,b]))
  obtain ⟨V,second,keep'⟩ := prepare.merge next
  have last := keep' c d (by grind) (by grind) (by grind) (by grind) later
  rw [aux] at second
  obtain ⟨W,result,_⟩ := second.merge last
  exact ⟨W,result.change (List.perm_append_comm (l₁:=[a,b]) (l₂:=[c,d,e]))⟩

theorem concrete
    {x q s g : Int}
    (start : Good m [-q,q] D)
    (ab : Touch x (-x-q) D)
    (je : Touch (-g) (q+g) D)
    (cd : Touch s (-s-g) D)
    (sep : [x,-x-q,-g,q+g,s,-s-g].Nodup) :
    GrahamFor (2*m+1) [x,-x-q,s,-s-g,q+g] := by
  have first : Good m [x+(-x-q),-g+(q+g)] D := by
    rwa [show x+(-x-q)= -q by omega,show -g+(q+g)=q by omega]
  obtain ⟨_,w⟩ := three_merges first ab je cd (by omega) sep
  exact w.graham

#print axioms concrete
end Graham.Pent
