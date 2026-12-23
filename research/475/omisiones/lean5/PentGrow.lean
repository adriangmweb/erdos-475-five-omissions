import PentFrame

namespace Graham.Pent

def clip (a : Nat) := if a ≤ 46 then a else 48 - a%2

def Peer (x y : Nat) : Prop := clip x = clip y

def full (n : Nat) := 2^n-1
def field (b s n : Nat) := (b >>> s) &&& full n

/-- Widen a field while preserving 19 bits at each end. The
interior is retained only when all of its source bits are set. -/
def stretch (b s h n : Nat) : Nat :=
  let center := if field b (s+19) (h-38) = full (h-38) then full (n-38) else 0
  field b s 19 ||| (center <<< 19) ||| (field b (s+h-19) 19 <<< (n-19))

def wing (b s c h n : Nat) :=
  if c ≤ 46 then field b s n else stretch b s h n

def side (t u : Nat) := if t=2 then u-1 else u+1

def extend (t u d b : Nat) :=
  let U := clip u
  let D := clip d
  wing b 0 U U u |||
    (wing b U D D d <<< u) |||
    (wing b (U+D) U (side t U) (side t u) <<< (u+d))

def expandRow (b : Book) : Book := fun q t u d r k =>
  let w := b q t (clip u) (clip d) r k
  if w=0 then 0 else extend t u d (w-1) + 1

variable {b n i j u d U D w s h c l : Nat}

theorem bit_full (n i : Nat) : (full n).testBit i = true ↔ i<n := by
  simp only [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem bit_field (b s n i : Nat) :
    (field b s n).testBit i = true ↔ i<n ∧ b.testBit (s+i) = true := by
  simp only [field,Nat.testBit_and,Bool.and_eq_true,bit_full,Nat.testBit_shiftRight,and_comm]

theorem bit_stretch (w : 38 ≤ n) :
    (stretch b s h n).testBit i = true ↔
      (i < 19 ∧ b.testBit (s+i) = true) ∨
      (19 ≤ i ∧ i < n-19 ∧ field b (s+19) (h-38) = full (h-38)) ∨
      (n-19 ≤ i ∧ i < n ∧ b.testBit (s+h-19+(i-(n-19))) = true) := by
  simp only [stretch,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,bit_field]
  rw [or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · split <;> simp only [bit_full,Nat.zero_testBit,Bool.false_eq_true] <;> try omega
    rename_i neg
    simp [neg]
  · rw [←and_assoc,←and_assoc]
    exact and_congr (by omega) Iff.rfl

theorem Peer.relate (p : Peer u U) :
    clip u = clip U ∧ (u=U ∨ (46<u ∧ 46<U)) := by
  refine ⟨p,?_⟩
  unfold Peer clip at p
  split at p <;> split at p <;> omega

theorem Long.peer (p : Long u U) : Peer u U := by
  unfold Peer clip
  unfold Long at p
  split <;> split <;> omega

theorem Peer.small (p : Peer u U) (h : clip u ≤ 46) : u=U ∧ u≤46 := by
  have := p.relate
  unfold clip at h
  split at h <;> omega

theorem Peer.large (p : Peer u U) (h : ¬ clip u ≤ 46) : 46<u ∧ 46<U := by
  have := p.relate
  unfold clip at h
  split at h <;> omega

theorem wing_hit (p : Peer u U)
    (ends : u≤n+1 ∧ n≤u+1 ∧ U≤l+1 ∧ l≤U+1)
    (len : (n:Int)-u=(l:Int)-U)
    (left : Same 24 i j)
    (right : Same 24 ((i:Int)-u) ((j:Int)-U)) :
    (wing b s (clip u) h n).testBit i = true ↔ (wing b s (clip U) h l).testBit j = true := by
  unfold wing
  rw [←p.relate.1]
  split
  · rename_i small
    have := p.small small
    rw [bit_field,bit_field]
    unfold Same at *
    by_cases ii : i=j
    · rw [ii,show n=l by omega]
    · omega
  · rename_i big
    have := p.large big
    rw [bit_stretch (by omega),bit_stretch (by omega)]
    unfold Same at *
    apply or_congr
    · by_cases lo : i<19
      · rw [show i=j by omega]
      · simp only [lo,show ¬ j<19 by omega,false_and]
    apply or_congr
    · exact and_congr (by omega) (and_congr (by omega) Iff.rfl)
    rw [←and_assoc,←and_assoc]
    by_cases hi : n-19≤i ∧ i<n
    · rw [show i-(n-19)=j-(l-19) by omega]
      exact and_congr (by omega) Iff.rfl
    · simp only [hi,show ¬ (l-19≤j ∧ j<l) by omega,false_and]

theorem wing_bd (e : clip c ≤ 46 ∨ 38 ≤ n) (hw : (wing b s (clip c) h n).testBit i = true) :
    i<n := by
  unfold wing at hw
  split at hw
  · exact ((bit_field _ _ _ _).mp hw).1
  · rw [bit_stretch (by omega)] at hw
    omega

end Graham.Pent
