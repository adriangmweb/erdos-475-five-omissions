import Bloque
namespace Graham

def label (e : Nat × Nat) := e.1 + e.2
def odds (n : Nat) := (List.range n).map (fun i => 2*i+1)
def sums (w : List Nat) : List Nat := w.zipWith (· + ·) w.tail

theorem Adds.extra {n i : Nat} {edges final : Edges} (add : Adds n i edges final) :
    ∃ more, final = more ++ edges ∧ (odds i ++ more.map label).Perm (odds n) := by
  induction add with
  | done =>
    exact ⟨[],by simp,by simp⟩
  | @step i x y edges final before sum rest ih =>
    obtain ⟨more,e,h⟩ := ih
    refine ⟨more ++ [(x,y)],by rw [e]; simp,?_⟩
    have eq : odds (i+1) = odds i ++ [label (x,y)] := by
      simp [odds,List.range_succ,label,sum]
    rw [eq,List.append_assoc] at h
    rw [List.map_append]
    exact (List.perm_append_comm.append_left _).trans h

theorem perm_deg {a b : Edges} (p : a.Perm b) (j : Nat) : deg j a = deg j b := by
  induction p with
  | nil => rfl
  | cons e _ ih =>
    cases e
    simp [deg,ih]
  | swap e f _ =>
    cases e
    cases f
    simp only [deg]
    omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem positive_end {edges : Edges} {j : Nat} (h : 0 < deg j edges) :
    ∃ e ∈ edges, j = e.1 ∨ j = e.2 := by
  induction edges with
  | nil => simp [deg] at h
  | cons e rest ih =>
    by_cases q : j = e.1 ∨ j = e.2
    · exact ⟨e,List.mem_cons_self,q⟩
    have eq := not_or.mp q
    obtain ⟨x,y⟩ := e
    simp [deg,point,eq.1,eq.2] at h
    obtain ⟨f,inList,t⟩ := ih h
    exact ⟨f,List.mem_cons_of_mem _ inList,t⟩

theorem remove_edge {edges : Edges} {e : Nat × Nat} (h : e ∈ edges) :
    ∃ rest, edges.Perm (e::rest) := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp h
  refine ⟨l ++ r,?_⟩
  rw [eq]
  simp

theorem no_end {edges : Edges} {j : Nat} (zero : deg j edges = 0)
    (e : Nat × Nat) (he : e ∈ edges) : j ≠ e.1 ∧ j ≠ e.2 := by
  obtain ⟨rest,p⟩ := remove_edge he
  rw [perm_deg p] at zero
  obtain ⟨x,y⟩ := e
  simp only [deg,point] at zero
  simp only
  split at zero <;> split at zero <;> omega

/-- Estado tras recorrer un prefijo. Cada vértice vivo necesita grado dos
incluyendo como incidencias los extremos aún pendientes. -/
structure Pending (n a b : Nat) (live : Nat → Bool) (edges : Edges) : Prop where
  inside : Inside n edges
  degrees : ∀ j, j ≤ n → deg j edges + point a j + point b j = if live j then 2 else 0
  start : a ≤ n
  finish : b ≤ n
  cover : ∀ c, Respects edges c → (c a ↔ c b) →
      ∀ j, j ≤ n → live j = true → (c j ↔ c a)

variable {a b n y : Nat} {live : Nat → Bool} {edges tail : Edges} {e : Nat × Nat}

theorem Pending.alive (p : Pending n a b live edges) : live a = true := by
  have h := p.degrees a p.start
  have pa : point a a = 1 := by simp [point]
  split at h <;> first | assumption | omega

theorem Pending.stop (p : Pending n a a live edges) :
    edges = [] ∧ ∀ j, j ≤ n → live j = true → j = a := by
  have z : deg a edges = 0 := by
    have h := p.degrees a p.start
    simp [p.alive,point] at h
    omega
  have all : ∀ j, j ≤ n → live j = true → j = a := by
    have r : Respects edges (fun j => j = a) := by
      intro e he
      obtain ⟨x,y⟩ := no_end z e he
      simp [Ne.symm x,Ne.symm y]
    intro j hj l
    exact (p.cover _ r Iff.rfl j hj l).mpr rfl
  refine ⟨?_,all⟩
  cases edges with
  | nil => rfl
  | cons e rest =>
    have inside := p.inside e List.mem_cons_self
    have out := (no_end z e List.mem_cons_self).1
    have dead : live e.1 ≠ true := fun h => out (all _ inside.1 h).symm
    have h := p.degrees e.1 inside.1
    obtain ⟨x,y⟩ := e
    simp [deg,dead,point] at h

theorem Pending.take (p : Pending n a b live edges) (ne : a ≠ b) :
    ∃ e y tail, edges.Perm (e::tail) ∧ ((e = (a,y)) ∨ (e = (y,a))) ∧ a ≠ y ∧ y ≤ n := by
  have h := p.degrees a p.start
  simp [p.alive,point,ne] at h
  obtain ⟨e,inList,use⟩ := positive_end (j:=a) (edges:=edges) (by omega)
  obtain ⟨t,perm⟩ := remove_edge inList
  have ⟨x,y,diff⟩ := p.inside e inList
  obtain ⟨s,t'⟩ := e
  rcases use with u | u
  · exact ⟨(s,t'),t',t,perm,Or.inl (by rw [u]),by rw [u]; exact diff,y⟩
  · exact ⟨(s,t'),s,t,perm,Or.inr (by rw [u]),by rw [u]; exact Ne.symm diff,x⟩

def dropLive (live : Nat → Bool) (a j : Nat) := live j && decide (j ≠ a)

theorem Pending.reduce (p : Pending n a b live edges) (ne : a ≠ b)
    (perm : edges.Perm (e::tail)) (used : e = (a,y) ∨ e = (y,a))
    (diff : a ≠ y) (yn : y ≤ n) : Pending n y b (dropLive live a) tail := by
  have degs : ∀ j, deg j edges = deg j tail + point a j + point y j := by
    intro j
    rw [perm_deg perm]
    rcases used with rfl | rfl
    · rfl
    · rw [deg]
      omega
  have z : deg a tail = 0 := by
    have h := p.degrees a p.start
    simp [degs,p.alive,point,ne,diff] at h
    omega
  constructor
  · exact fun f hf => p.inside f (perm.mem_iff.mpr (List.mem_cons_of_mem _ hf))
  · intro j hj
    by_cases ha : j = a
    · subst j
      simp [dropLive,z,point,ne,diff]
    · have h := p.degrees j hj
      simp [degs,point,ha] at h
      simpa [dropLive,point,ha] using h
  · exact yn
  · exact p.finish
  · intro c ok agree j hj alive
    let d := fun k => if k = a then c y else c k
    have same : ∀ k, a ≠ k → (d k ↔ c k) := fun k h => by simp [d,Ne.symm h]
    have start : d a ↔ c y := by simp [d]
    have whole : Respects edges d := by
      intro f hf
      rcases List.mem_cons.mp (perm.mem_iff.mp hf) with h | h
      · subst f
        rcases used with rfl | rfl
        · exact start.trans (same y diff).symm
        · exact (same y diff).trans start.symm
      · have ⟨h1,h2⟩ := no_end z f h
        exact ((same f.1 h1).trans (ok f h)).trans (same f.2 h2).symm
    have agree' := (start.trans agree).trans (same b ne).symm
    simp [dropLive] at alive
    exact ((same j (Ne.symm alive.2)).symm.trans (p.cover d whole agree' j hj alive.1)).trans start

end Graham
