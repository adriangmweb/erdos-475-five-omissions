import PentGlobal

/-! A fixed-width bit reversal for the sample checks. The kernel checks a
routing identity on positions, independently of the input word. -/
namespace Graham.Pent.CutProof

variable {i n x s : Nat} {ss : List Nat}

def allBelow (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | n+1 => p n && allBelow p n

theorem all_ok {p : Nat → Bool} (h : allBelow p n = true) : ∀ i, i<n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    intro i hi
    by_cases eq : i=n
    · exact eq ▸ h.1
    exact ih h.2 i (by omega)

def stripe (s : Nat) : Nat := full 1024 / ((1 <<< s)+1)

def swap (s x : Nat) : Nat :=
  ((x >>> s) &&& stripe s) ||| ((x &&& stripe s) <<< s)

def source (s i : Nat) : Nat :=
  if (stripe s).testBit i then
    if decide (s ≤ i) && (stripe s).testBit (i-s) then 1024 else i+s
  else i-s

theorem swap_bit (valid : source s i < 1024) (hit : (swap s x).testBit i = true) :
    x.testBit (source s i) = true := by
  simp only [swap,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  unfold source at valid ⊢
  split
  · rename_i lo
    rw [ite_eq_left lo] at valid
    split
    · rename_i both
      rw [ite_eq_left both] at valid
      omega
    · rename_i high
      simp only [Bool.and_eq_true,decide_eq_true_eq] at high
      rcases hit with h|h
      · simpa only [Nat.add_comm s i] using h.1
      · exact (high ⟨h.1,h.2.2⟩).elim
  · rename_i no
    exact (hit.resolve_left (fun h => no h.2)).2.1

def perm : List Nat → Nat → Nat
 | [],x => x
 | s::ss,x => swap s (perm ss x)

def path : List Nat → Nat → Nat
 | [],i => i
 | s::ss,i =>
   let j := source s i
   if j < 1024 then path ss j else 1024

theorem perm_bit (valid : path ss i < 1024) (hit : (perm ss x).testBit i = true) :
    x.testBit (path ss i) = true := by
  induction ss generalizing i with
  | nil => exact hit
  | cons s ss ih =>
    simp only [path] at valid ⊢
    split at valid
    · rename_i h
      rw [ite_eq_left h]
      exact ih valid (swap_bit h hit)
    · omega

def stages : List Nat := [1,2,4,8,16,32,64,128,256,512]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem routing : allBelow (fun i => path stages i == 1023-i) 1024 = true := by
  decide +kernel

def fastMirror (n x : Nat) :=
  if n ≤ 1024 then ((perm stages x >>> (1024-n)) &&& full n) else 0

theorem fast_bit (hit : (fastMirror n x).testBit i = true) :
    (mirrorBits n x).testBit i = true := by
  unfold fastMirror at hit
  split at hit
  · rename_i size
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,bit_full] at hit
    have eq := beq_iff_eq.mp (all_ok routing ((1024-n)+i) (by omega))
    have valid : path stages ((1024-n)+i) < 1024 := by omega
    have h := perm_bit valid hit.1
    rw [eq,show 1023-((1024-n)+i)=n-1-i by omega] at h
    exact mirror_get_iff.mpr ⟨hit.2,h⟩
  · simp at hit

def fast (n x : Nat) := if x=0 then 0 else fastMirror n (x-1)+1

theorem fast_sub {y : Nat} (sub : IsSub x y) : IsSub (fast n x) (reflectCode n y) := by
  by_cases z : x=0
  · simp [fast,z,IsSub]
  have ny := (sub z).1
  intro _
  refine ⟨flip_present.mpr ny,?_⟩
  intro w h
  have t := h.2.2
  rw [fast,ite_eq_right z,Nat.add_sub_cancel] at t
  obtain ⟨le,bit⟩ := mirror_get_iff.mp (fast_bit t)
  have old := (sub z).2 (↑(n-1-w.toNat : Nat)) ⟨z, by omega, by simpa using bit⟩
  refine ⟨flip_present.mpr ny,h.2.1,?_⟩
  rw [reflectCode,ite_eq_right ny,Nat.add_sub_cancel]
  exact mirror_get_iff.mpr ⟨le,by simpa using old.2.2⟩

end Graham.Pent.CutProof
