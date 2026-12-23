import Local
import Bosque
namespace Graham

def Board.cut (f : Board) (n i : Nat) : Cut where
  L j := if j ≤ i then 2 - f.degree (i-j) else 0
  R j := if i+1+j ≤ n then f.degree (i+1+j) else 0
  tied j := j ≤ i ∧ i+1+j ≤ n ∧ f.degree (i-j) = 1 ∧
              f.degree (i+1+j) = 1 ∧ f.mate (i-j) = i+1+j

variable {f : Board} {n i K d : Nat}

theorem cut_tied (f : Board) (n i j : Nat) (t : (f.cut n i).tied j) :
    (f.cut n i).L j = 1 ∧ (f.cut n i).R j = 1 := by
  obtain ⟨hl,hr,a,b,_⟩ := t
  simp [Board.cut, hl, hr, a, b]

theorem cut_bounds (v : Valid (f.cut n i) K (n-i)) (leg : Legal (f.cut n i) d) :
    d ≤ i ∧ i+1+d ≤ n := by
  have fit := leg.fits v
  have h := leg.1
  simp only [Board.cut] at h
  split at h <;> omega

theorem cut_separate (m : Matched f n) (v : Valid (f.cut n i) K (n-i))
    (leg : Legal (f.cut n i) d) : Separate f n (i-d) (i+1+d) := by
  obtain ⟨hl,hr⟩ := cut_bounds v leg
  obtain ⟨a,b,c⟩ := leg
  simp only [Board.cut, hl, hr, ↓reduceIte] at a b c
  have fx : f.Free n (i-d) := ⟨by omega,by omega⟩
  have fy : f.Free n (i+1+d) := ⟨hr,b⟩
  refine ⟨fx,fy,by omega,?_⟩
  intro adj
  have left := m.fixed (i-d) fx
  have right := m.fixed (i+1+d) fy
  have g := m.back (i-d) fx
  rw [adj] at g
  apply c
  exact ⟨trivial,trivial,by omega,by omega,adj⟩

theorem cut_advance (m : Matched f n) (v : Valid (f.cut n i) K (n-i))
    (leg : Legal (f.cut n i) d) :
    Advance (f.cut n i) ((f.join (i-d) (i+1+d)).cut n (i+1)) d := by
  obtain ⟨hl,hr⟩ := cut_bounds v leg
  have a := cut_separate m v leg
  have b := m.addEdge a
  have hy : i+1 ≤ n := by omega
  constructor
  · have hh := b.bound (i+1) hy
    have ne : i+1 ≠ i-d := by omega
    by_cases zero : d = 0
    · subst d
      have := a.right.2
      simp [added,Board.cut,Board.join,point,hy] at this ⊢
      omega
    · simp [added,Board.cut,Board.join,point,ne,hy,zero,Ne.symm zero] at hh ⊢
      omega
  · intro j
    have u : i+1-(j+1) = i-j := by omega
    by_cases hj : j ≤ i
    · have h := b.bound (i-j) (by omega)
      have ne : i-j ≠ i+1+d := by omega
      have eq : i-j = i-d ↔ j = d := by omega
      simp only [Board.cut, Board.join, point, u, Nat.add_le_add_iff_right,
        hj, ↓reduceIte, ne, eq] at h ⊢
      split <;> split at h <;> omega
    · have ne : j ≠ d := by omega
      simp [Board.cut, hj, point, ne]
  · intro j
    have eq : i+1+1+j = i+1+(j+1) := by omega
    have ne : i+1+(j+1) ≠ i-d := by omega
    simp only [Board.cut,added,Board.join,eq,point,ne,↓reduceIte,Nat.add_zero,
      Nat.add_right_inj]
    split
    · rfl
    · next high =>
        have nd : j+1 ≠ d := by omega
        simp [nd]
  · exact cut_tied _ _ _
  · intro j diff t t'
    obtain ⟨hj,_,hdeg,_,mate⟩ := t
    have u : i+1-(j+1) = i-j := by omega
    have neq : ∀ l, f.Free n l → i+1+j ≠ l → i-j ≠ f.mate l := by
      intro l fl h he
      rw [he,m.back l fl] at mate
      exact h mate.symm
    have p := neq (i-d) a.left (by omega)
    have q := neq (i+1+d) a.right (by omega)
    have mt := t'.2.2.2.2
    simp [Board.join,u,p,q,mate] at mt
    omega
  · intro l r tied
    simp [Board.cut,hl,hr] at l r
    have p := (m.fixed _ a.left).mpr (by omega)
    have q := (m.fixed _ a.right).mpr r
    have u : i+1-(d+1) = i-d := by omega
    have mt := tied.2.2.2.2
    simp [Board.join,u,p,q] at mt
    omega

end Graham
