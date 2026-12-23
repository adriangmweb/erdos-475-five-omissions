import Semilla
namespace Graham

/-! Se evitan colisiones con el extremo b permutando a lo sumo tres pesos.
No hay que reservar una arista ordinaria para resolver un conflicto. -/
structure Plan (b w : Nat) (M : List Nat) (es : Edges) : Prop where
  src : es.map Prod.fst = M
  dst : (es.map Prod.snd).Nodup
  avoid : b ∉ es.map Prod.snd
  widths : (es.map width).Perm (List.range' w M.length 2)
  high : ∀ c ∈ M, ∃ t ∈ es.map Prod.snd, c+w+2*M.length ≤ t+4

variable {b w x y z : Nat} {U V : List Nat} {p q : Edges}

theorem Plan.limits (h : Plan b w U p) (pos : 0 < w) (e : Nat × Nat) (m : e ∈ p) :
    e.1 ∈ U ∧ e.1+w ≤ e.2 ∧ e.2+2 ≤ e.1+w+2*U.length := by
  have mem := h.widths.mem_iff.mp (List.mem_map.mpr ⟨e,m,rfl⟩)
  obtain ⟨i,lt,eq⟩ := List.mem_range'.mp mem
  unfold width at eq
  have member : e.1 ∈ U := by rw [←h.src]; exact List.mem_map.mpr ⟨e,m,rfl⟩
  exact ⟨member,by omega,by omega⟩

theorem Plan.merge (l : Plan b w U p) (r : Plan b (w+2*U.length) V q)
    (pos : 0 < w) (sep : ∀ a ∈ U, ∀ c ∈ V, a < c) : Plan b w (U++V) (p++q) := by
  constructor
  · rw [List.map_append,l.src,r.src]
  · rw [List.map_append,List.nodup_append]
    refine ⟨l.dst,r.dst,?_⟩
    intro a ha c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    have hl := l.limits pos e he
    have hr := r.limits (by omega) g hg
    have := sep e.1 hl.1 g.1 hr.1
    omega
  · rw [List.map_append, List.mem_append]
    exact not_or.mpr ⟨l.avoid,r.avoid⟩
  · rw [List.map_append,List.length_append,←List.range'_append]
    exact l.widths.append r.widths
  · intro c hc
    rw [List.map_append,List.length_append]
    by_cases empty : V = []
    · subst V
      rw [List.append_nil] at hc
      obtain ⟨t,mt,hi⟩ := l.high c hc
      exact ⟨t,List.mem_append.mpr (Or.inl mt),by simpa using hi⟩
    have larger : ∃ a ∈ V, c ≤ a := by
      rcases List.mem_append.mp hc with u | v
      · exact ⟨V.getLast empty,List.getLast_mem empty,Nat.le_of_lt (sep c u _ (List.getLast_mem empty))⟩
      · exact ⟨c,v,Nat.le_refl _⟩
    obtain ⟨a,ma,le⟩ := larger
    obtain ⟨t,mt,hi⟩ := r.high a ma
    exact ⟨t,List.mem_append.mpr (Or.inr mt),by omega⟩

theorem one (avoid : x+w ≠ b) : Plan b w [x] [(x,x+w)] := by
  constructor
  · rfl
  · simp
  · simp [Ne.symm avoid]
  · simp [width,List.range'_succ]
  · intro c h
    have : c = x := List.mem_singleton.mp h
    exact ⟨x+w,by simp,by simp; omega⟩

theorem two (hit : x+w = b) (lt : x < y) (gap : y ≠ x+2) :
    Plan b w [x,y] [(x,x+(w+2)),(y,y+w)] := by
  constructor
  · rfl
  · simp
    omega
  · simp
    omega
  · simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,
      List.range'_succ,List.range'_zero,width,Nat.add_sub_cancel_left]
    exact List.Perm.swap _ _ _
  · intro c h
    simp at h
    exact ⟨y+w,by simp,by simp; omega⟩

theorem three (hit : x+w = b) (gap : y = x+2) (lt : y < z) :
    Plan b w [x,y,z] [(x,x+(w+2+2)),(y,y+w),(z,z+(w+2))] := by
  constructor
  · rfl
  · simp
    omega
  · simp
    omega
  · simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,
      List.range'_succ,List.range'_zero,width,Nat.add_sub_cancel_left]
    exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  · intro c h
    simp at h
    exact ⟨z+(w+2),by simp,by simp; omega⟩

theorem assign (b w : Nat) (M : List Nat) (pos : 0 < w) (odd : w%2 = 1)
    (up : M.Pairwise (· < ·))
    (protect : ∀ x ∈ M, x+w ≤ b → b ∈ M) : ∃ es, Plan b w M es := by
  cases M with
  | nil => exact ⟨[],by constructor <;> simp⟩
  | cons x tail =>
    have ⟨low,rest⟩ := List.pairwise_cons.mp up
    have keep : ∀ y ∈ tail, y+(w+2) ≤ b → b ∈ tail := by
      intro y my eq
      have := low y my
      have mem := protect x List.mem_cons_self (by omega)
      exact (List.mem_cons.mp mem).resolve_left (by omega)
    by_cases hit : x+w = b
    · have h := List.mem_cons.mp (protect x List.mem_cons_self (by omega))
      have member := h.resolve_left (by omega)
      cases tail with
      | nil => contradiction
      | cons y last =>
        have xy := low y List.mem_cons_self
        have ⟨low',rest'⟩ := List.pairwise_cons.mp rest
        by_cases gap : y = x+2
        · have neq : b ≠ y := by omega
          have member' := (List.mem_cons.mp member).resolve_left neq
          cases last with
          | nil => contradiction
          | cons z us =>
            have yz := low' z List.mem_cons_self
            have ⟨low'',rest''⟩ := List.pairwise_cons.mp rest'
            have keep' : ∀ a ∈ us, a+(w+2*[x,y,z].length) ≤ b → b ∈ us := by
              intro a ha h
              have := low'' a ha
              simp at h
              omega
            obtain ⟨es,p⟩ := assign b (w+2*[x,y,z].length) us (by omega)
              (by simp; omega) rest'' keep'
            refine ⟨_,(three hit gap yz).merge p pos ?_⟩
            intro a ha c hc
            simp at ha
            have := low'' c hc
            omega
        · have keep' : ∀ a ∈ last, a+(w+2*[x,y].length) ≤ b → b ∈ last := by
            intro a ha h
            have := low' a ha
            simp at h
            omega
          obtain ⟨es,p⟩ := assign b (w+2*[x,y].length) last (by omega)
            (by simp; omega) rest' keep'
          refine ⟨_,(two hit xy gap).merge p pos ?_⟩
          intro a ha c hc
          simp at ha
          have := low' c hc
          omega
    · obtain ⟨es,p⟩ := assign b (w+2) tail (by omega) (by omega) rest keep
      refine ⟨_,(one hit).merge p pos ?_⟩
      intro a ha c hc
      rw [List.mem_singleton] at ha
      rw [ha]
      exact low c hc
termination_by M.length
decreasing_by all_goals subst_vars <;> simp <;> omega

end Graham
