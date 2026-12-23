import General
namespace Graham

def upper : List Int → Nat
  | [] => 0
  | x::xs => x.toNat + upper xs

def lower : List Int → Nat
  | [] => 0
  | x::xs => (-x).toNat + lower xs

structure Fits (k a b : Nat) (v : List Int) : Prop where
  dim : v.length = k
  pos : upper v ≤ a
  neg : lower v ≤ b

/-- Al anteponer una entrada positiva se paga su coste en el primer
presupuesto. Al anteponer una negativa se paga en el segundo. El cero
pertenece solo al primer grupo. -/
def ball : Nat → Nat → Nat → List (List Int)
  | 0, _, _ => [[]]
  | k+1, a, b =>
    (List.range (a+1)).flatMap (fun i =>
       (ball k i b).map (fun v => ((a:Int)-i)::v)) ++
    (List.range b).flatMap (fun j =>
       (ball k a j).map (fun v => ((j:Int)-b)::v))

theorem ball_fits {k a b : Nat} {v : List Int} (h : v ∈ ball k a b) : Fits k a b v := by
  induction k generalizing a b v with
  | zero =>
    simp [ball] at h
    subst v
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    rw [ball,List.mem_append] at h
    rcases h with p | q
    · obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp p
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
      obtain ⟨d,u,l⟩ := ih hw
      have := List.mem_range.mp hi
      constructor <;> simp only [List.length_cons,upper,lower] <;> omega
    · obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp q
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
      obtain ⟨d,u,l⟩ := ih hw
      have := List.mem_range.mp hj
      constructor <;> simp only [List.length_cons,upper,lower] <;> omega

theorem rows_simple {n : Nat} {key : Nat → Int} {row : Nat → List (List Int)}
    (inv : ∀ i j, key i = key j → i = j) (simple : ∀ i, (row i).Nodup) :
    ((List.range n).flatMap (fun i => (row i).map (fun v => key i::v))).Nodup := by
  rw [List.Nodup,List.pairwise_flatMap]
  constructor
  · intro i _
    exact map_injective (simple i) (fun _ _ _ _ e => (List.cons.inj e).2)
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j ne x hx y hy eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact ne (inv _ _ (List.cons.inj eq).1)

theorem ball_simple (k a b : Nat) : (ball k a b).Nodup := by
  induction k generalizing a b with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball,List.nodup_append]
    refine ⟨rows_simple (key:=fun i => (a:Int)-i) (row:=fun i => ball k i b)
      (by intros; omega) (fun _ => ih _ _),
      rows_simple (key:=fun j => (j:Int)-b) (row:=fun j => ball k a j)
      (by intros; omega) (fun _ => ih _ _),?_⟩
    intro x hx y hy eq
    obtain ⟨i,hi,mm⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,mq⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mq
    have := (List.cons.inj eq).1
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    omega

theorem size_closed (v : List Int) (H : Nat) (up : upper v ≤ H) (down : lower v ≤ H) :
    sizeAbs (-v.sum::v) ≤ 2*H := by
  have relation : ∀ l : List Int,
      sizeAbs l = upper l + lower l ∧ l.sum = (upper l:Int)-lower l := by
    intro l
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x t ih =>
      rw [size_add,upper,lower,List.sum_cons]
      omega
  have := relation v
  rw [size_add,Int.natAbs_neg]
  omega

theorem local_bounds {v : List Int} {x : Int} (h : x ∈ v) :
    x.toNat ≤ upper v ∧ (-x).toNat ≤ lower v := by
  induction v with
  | nil => contradiction
  | cons y l ih =>
    rw [upper,lower]
    rcases List.mem_cons.mp h with e | e
    · subst y
      omega
    · have := ih e
      omega

def diffVec (u v : List Int) := u.zipWith (· - ·) v

theorem diff_size (u v : List Int) :
    upper (diffVec u v) ≤ upper u + lower v ∧ lower (diffVec u v) ≤ lower u + upper v := by
  induction u generalizing v with
  | nil => simp [diffVec,upper,lower]
  | cons x l ih =>
    cases v with
    | nil => simp [diffVec,upper,lower]
    | cons y r =>
      have := ih r
      change upper ((x-y)::diffVec l r) ≤ _ ∧ lower ((x-y)::diffVec l r) ≤ _
      simp only [upper,lower]
      omega

end Graham
