import Enlaces
namespace Graham

def signAt (es : Edges) (x y : Nat) : Int := if (x,y) ∈ es then -(x:Int) else (x:Int)
def ordinary (M : List Nat) (x : Nat) : Bool := decide (x ≠ 0 ∧ x ∉ M)
def part (M : List Nat) (es : Edges) (x y : Nat) : List Int :=
  if ordinary M x then [-(x:Int),x] else [signAt es x y]
def expand (M : List Nat) (es : Edges) : List Nat → List Int
  | [] => []
  | x::xs => part M es x (xs.headD x) ++ expand M es xs

def Covered (es : Edges) (w : List Nat) :=
  ∀ e ∈ es, e.1 ∈ w.tail → e ∈ links w

variable {M xs : List Nat} {n b x y z : Nat} {es : Edges}

theorem unique_source (u : (es.map Prod.fst).Nodup) (a : (x,y) ∈ es) (c : (x,z) ∈ es) :
    y = z := by
  induction es with
  | nil => contradiction
  | cons e l ih =>
    rw [List.map_cons,List.nodup_cons] at u
    rcases List.mem_cons.mp a with h | h <;> rcases List.mem_cons.mp c with k | k
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · subst e
      exact False.elim (u.1 (List.mem_map.mpr ⟨_,k,rfl⟩))
    · subst e
      exact False.elim (u.1 (List.mem_map.mpr ⟨_,h,rfl⟩))
    · exact ih u.2 h k

theorem tail_covered (h : Covered es (x::y::xs)) (u : (x::y::xs).Nodup) :
    Covered es (y::xs) := by
  intro e he hm
  change e.1 ∈ xs at hm
  have g : e ∈ canon (x,y) :: links (y::xs) :=
    h e he (List.mem_cons_of_mem _ hm)
  refine (List.mem_cons.mp g).resolve_left ?_
  intro eq
  have ⟨hx,ht⟩ := List.nodup_cons.mp u
  have hy := (List.nodup_cons.mp ht).1
  rcases canon_cases (x:=x) (y:=y) with c | c
  · rw [eq,c] at hm
    exact hx (List.mem_cons_of_mem _ hm)
  · rw [eq,c] at hm
    exact hy hm

theorem Folds.side (h : Folds n b M es) (u : (x::y::xs).Nodup)
    (cov : Covered es (x::y::xs)) (hy : y ∈ M) :
    ((y,x) ∈ es ∨ (y,xs.headD y) ∈ es) ∧ ¬((y,x) ∈ es ∧ (y,xs.headD y) ∈ es) := by
  have hx := (List.nodup_cons.mp u).1
  have hy' := (List.nodup_cons.mp (List.nodup_cons.mp u).2).1
  have ne : x ≠ y := fun eq => hx (List.mem_cons.mpr (Or.inl eq))
  have nx : x ≠ xs.headD y := by
    cases xs with
    | nil => exact ne
    | cons t l =>
      intro e
      exact hx (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e)))
  have un : (es.map Prod.fst).Nodup := by rw [h.src]; exact ascending_nodup _ h.sorted
  refine ⟨?_,fun both => nx (unique_source un both.1 both.2)⟩
  rw [←h.src] at hy
  obtain ⟨⟨r,t⟩,edge,eq⟩ := List.mem_map.mp hy
  change r = y at eq
  subst r
  have present : (y,t) ∈ canon (x,y) :: links (y::xs) :=
    cov (y,t) edge List.mem_cons_self
  rcases List.mem_cons.mp present with a | l
  · left
    rcases canon_cases (x:=x) (y:=y) with c | c
    · have eq := (Prod.mk.inj (a.trans c)).1
      exact False.elim (ne eq.symm)
    · rw [a.trans c] at edge
      exact edge
  · right
    cases xs with
    | nil => contradiction
    | cons z zs =>
      change (y,t) ∈ canon (y,z) :: links (z::zs) at l
      rcases List.mem_cons.mp l with a | tail
      · rcases canon_cases (x:=y) (y:=z) with c | c
        · rw [a.trans c] at edge
          exact edge
        · have eq := (Prod.mk.inj (a.trans c)).1
          exact False.elim (hy' (List.mem_cons.mpr (Or.inl eq)))
      · have member : canon (y,t) ∈ links (z::zs) := by rw [h.same _ edge]; exact tail
        exact False.elim (hy' (link_endpoints member).1)

theorem Folds.unmarked (h : Folds n b M es) (q : x ∉ M) (y : Nat) :
    (x,y) ∉ es := by
  intro e
  apply q
  rw [←h.src]
  exact List.mem_map.mpr ⟨_,e,rfl⟩

theorem Folds.first (h : Folds n b M es) (u : (x::y::xs).Nodup)
    (cov : Covered es (x::y::xs)) :
    (expand M es (y::xs)).head? = some (-signAt es y x) := by
  by_cases zero : y = 0
  · subst y
    simp [expand,part,ordinary,signAt]
  by_cases member : y ∈ M
  · have ⟨which,only⟩ := h.side u cov member
    rcases which with a | a
    · have o : (y,xs.headD y) ∉ es := fun p => only ⟨a,p⟩
      simp at o
      simp [expand,part,ordinary,member,signAt,a,o]
    · have o : (y,x) ∉ es := fun p => only ⟨p,a⟩
      simp at a
      simp [expand,part,ordinary,member,signAt,a,o]
  · simp [expand,part,ordinary,zero,member,signAt,h.unmarked member x]

theorem Folds.link_step (h : Folds n b M es) (x y : Nat) :
    -signAt es y x - signAt es x y = -(jump es (canon (x,y)) : Int) := by
  by_cases a : (x,y) ∈ es
  · have lt := (h.inside (x,y) a).2.1
    change x < y at lt
    have ne : (y,x) ∉ es := fun p => (Nat.lt_asymm lt) ((h.inside _ p).2.1)
    rw [h.same _ a]
    simp [signAt,ne,a,jump,width]
    omega
  by_cases c : (y,x) ∈ es
  · have lt := (h.inside (y,x) c).2.1
    change y < x at lt
    have can : canon (x,y) = (y,x) := by
      simp [canon,Nat.min_eq_right (Nat.le_of_lt lt),Nat.max_eq_left (Nat.le_of_lt lt)]
    rw [can]
    simp [signAt,c,a,jump,width]
    omega
  · rcases canon_cases (x:=x) (y:=y) with k | k
    all_goals rw [k]
    all_goals simp [signAt,a,c,jump,label] <;> omega

end Graham
