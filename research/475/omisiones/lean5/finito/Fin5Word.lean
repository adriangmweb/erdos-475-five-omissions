import CuatroLibres

/-! Compact candidate words are decoded in base p. Running sums in natural
numbers correspond to the integer prefixes of GrahamFor after reduction. -/
namespace Graham.Fin5

def prefixes (p : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | s, x::xs => (s+x)%p :: prefixes p (s+x) xs

theorem prefixes_ok (p s : Nat) (W : List Nat) :
    (((W.map Int.ofNat).scanl (· + ·) (s:Int)).map (modulo p)) =
    modulo p s :: (prefixes p s W).map Int.ofNat := by
  induction W generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.scanl_cons,List.map_cons,show (s:Int) + Int.ofNat x = ((s+x:Nat):Int) from rfl,ih]
    rw [prefixes,List.map_cons,show modulo p (s+x:Nat) = Int.ofNat ((s+x)%p) from
      (Int.natCast_emod (s+x) p).symm]

def decode (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, t => t%p :: decode p n (t/p)

end Graham.Fin5
