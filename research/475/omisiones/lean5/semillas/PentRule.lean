import PentDerive

namespace Graham.Pent.BookProof

variable {q t n u d a b i k x y z : Nat} {r : Bool} {tag : Tag} {B : Book}

/-- A join certificate uses at most four five-bit entries for each tag. -/
def cuts (B : Book) (q t n u d : Nat) (r : Bool) (k : Nat) : Nat → Nat → Nat
 | 0, _ => 0
 | l+1, w =>
   if w=0 then 0 else
   let c := (w &&& 31)-1
   let j := if r then d-1-c else c
   merge (cutCore B q t n u d r k j (d-1-j)) (cuts B q t n u d r k l (w >>> 5))

theorem cuts_ok (prev : Earlier B q n r) (u d k l w : Nat) :
    Certifies q t n (lowerEnd u d r) (otherEnd u d r) (which (lowerEnd u d r) k)
      (cuts B q t n u d r k l w) := by
  induction l generalizing w with
  | zero => exact noneOK
  | succ l ih =>
    rw [cuts]
    split
    · exact noneOK
    exact merge_ok (cut_ok prev _ _ _ _ _) (ih _)

def decode : Nat → Nat → List Nat
 | 0,_ => []
 | n+1,w => (w &&& 255)::decode n (w >>> 8)

/-- The low 20 bits select which tags may use this permutation. The
subsequent bytes encode its vertices, in the order of the path. -/
def trySeeds (q t n a b : Nat) (tag : Tag) (bit : Nat) : List Nat → Nat
 | [] => 0
 | w::ws =>
   let tail := trySeeds q t n a b tag bit ws
   if w.testBit bit then
     match seedMask q t n a b tag (decode n (w >>> 20)) with
     | none => tail
     | some m => merge (m+1) tail
   else tail

theorem trySeeds_ok (bit : Nat) (ws : List Nat) :
    Certifies q t n a b tag (trySeeds q t n a b tag bit ws) := by
  induction ws with
  | nil => exact noneOK
  | cons w ws ih =>
    simp only [trySeeds]
    split
    · split
      · exact ih
      · rename_i m h
        exact merge_ok (fun _ => seedMask_good h) ih
    · exact ih

def mirrorKey (q k : Nat) := if k=0 then 0 else if k<3 then 3-k else 15-q-k

def mirrorCode (q n x : Nat) :=
  if x=0 then 0 else mirrorBits (n-1-q) (x-1)+1

def sym (B : Book) (q t u d : Nat) (r : Bool) (k : Nat) : Nat :=
  if r then
    if t=0 then
      let j := mirrorKey q k
      if (which u j).mirror q (span 0 u d) = which (u+d) k then
        mirrorCode q (span 0 u d) (B q 0 u d false j)
      else 0
    else if k=0 then B q t u d false 0 else 0
  else 0

def Claim (q t u d : Nat) (r : Bool) (k x : Nat) : Prop :=
  Certifies q t (span t u d) (lowerEnd u d r) (otherEnd u d r)
    (which (lowerEnd u d r) k) x

theorem sym_ok (prev : Earlier B q (span t u d) r) (k : Nat) :
    Claim q t u d r k (sym B q t u d r k) := by
  cases r with
  | false => exact noneOK
  | true =>
    have val (j : Nat) : Certifies q t (span t u d) u (u+d) (which u j) (B q t u d false j) :=
      prev t u d false j (by simp [rank])
    simp only [Claim,lowerEnd,otherEnd,sym,↓reduceIte]
    split
    · rename_i ht
      subst t
      split
      · rename_i eq
        unfold mirrorCode
        split
        · exact noneOK
        rename_i nz
        intro _
        rw [←eq]
        exact (val _ nz).reflect
      · exact noneOK
    split
    · rename_i hk
      subst k
      intro nz
      exact (val _ nz).back rfl
    · exact noneOK

def derive (B : Book) (q t u d : Nat) (r : Bool) (k w : Nat) (ws : List Nat) : Nat :=
  let n := span t u d
  let bit := if r then 10+k else k
  let a := lowerEnd u d r
  let b := otherEnd u d r
  merge (sym B q t u d r k)
    (merge (cuts B q t n u d r k 4 ((w >>> (20*bit)) &&& 1048575))
      (trySeeds q t n a b (which a k) bit ws))

theorem derive_ok (prev : Earlier B q (span t u d) r) (k w : Nat) (ws : List Nat) :
    Claim q t u d r k (derive B q t u d r k w ws) :=
  merge_ok (sym_ok prev _) (merge_ok (cuts_ok prev _ _ _ _ _) (trySeeds_ok _ _))

def fits (x y : Nat) : Bool :=
  if x=0 then true else if y=0 then false else ((x-1) &&& (y-1)) == x-1

theorem fits_ok (h : fits x y = true) (cert : Claim q t u d r k y) :
    RowOK q t u d r k x := by
  intro nz
  simp only [fits,nz,↓reduceIte] at h
  split at h
  · contradiction
  rename_i pos
  exact (cert pos).less (beq_iff_eq.mp h)

end Graham.Pent.BookProof
