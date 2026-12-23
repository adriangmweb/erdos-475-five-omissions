import PentMirror

namespace Graham.Pent
open Mirror

/-- Labels 0,...,m-1 are numbered in from alternate ends. -/
def vertex (m a : Nat) : Int :=
  if a%2=0 then (a/2:Nat) else (m:Int)-1-(a/2:Nat)

def liftPoint (m a : Nat) (z : Int) : Int :=
  if a%2=0 then vertex m a+z else vertex m a-z

/-- The order of the labels and their successive unsigned differences.
An edge with index i has endpoint sum 2i+1 and magnitude m-1-i. -/
inductive Chain (m : Nat) : Nat → List Nat → List Nat → Prop
 | nil (a : Nat) : Chain m a [] []
 | link {a b d : Nat} {t l : List Nat}
   (e : a+b+2*d+1=2*m) (rest : Chain m b t l) : Chain m a (b::t) (d::l)

variable {m a b d : Nat} {l t : List Nat}

theorem point_step (e : a+b+2*d+1=2*m) (x : Int) :
    liftPoint m a ((d:Int)-x) = liftPoint m b x := by
  simp only [liftPoint,vertex]
  split <;> split <;> omega

theorem point_map (m a d : Nat) (l : List Nat) :
    (points (d::l)).map (liftPoint m a) =
      vertex m a :: (points l).map (fun x => liftPoint m a ((d:Int)-x)) := by
  have x0 : liftPoint m a 0 = vertex m a := by simp [liftPoint]
  simp only [points,zig,ps_cons,ps_flip,List.map_cons,List.map_map,x0,Int.sub_zero]
  rfl

theorem Chain.draw (c : Chain m a t l) :
    (points l).map (liftPoint m a) = (a::t).map (vertex m) := by
  induction c with
  | nil a => simp [points,zig,show partials []=[] from rfl,liftPoint]
  | @link a b d t l e _ ih =>
    rw [point_map,show (fun x => liftPoint m a ((d:Int)-x)) = liftPoint m b from
        funext (point_step e),ih]
    rfl

theorem Chain.narrow (c : Chain m a t l) (nd : (a::t).Nodup)
    (bound : ∀ i ∈ a::t, i < m) : Narrow m l := by
  have simple : ((a::t).map (vertex m)).Nodup := by
    apply map_injective nd
    intro x hx y hy e
    have := bound x hx
    have := bound y hy
    simp only [vertex] at e
    split at e <;> split at e <;> omega
  have position (x : Int) (mem : x ∈ points l) :
      0 ≤ liftPoint m a x ∧ liftPoint m a x < m := by
    have appears := List.mem_map_of_mem (f:=liftPoint m a) mem
    rw [c.draw] at appears
    obtain ⟨i,hi,e⟩ := List.mem_map.mp appears
    have := bound i hi
    rw [←e]
    unfold vertex
    split <;> omega
  rw [←c.draw] at simple
  refine ⟨simple.of_map (liftPoint m a) (fun _ _ h eq => h (congrArg (liftPoint m a) eq)),?_⟩
  intro x hx y hy
  have u := position x hx
  have v := position y hy
  unfold liftPoint at u v
  split at u <;> split at v <;> omega

/-- Abstract construction. The pair a,b has sum -q and the triple
c,d,e has sum q. Signs are handled by the two copies of the walk. -/
theorem from_path {x y z u v : Int} {q : Nat}
    (path : Narrow m l) (cover : (q::m::l).Perm (List.range' 1 m))
    (p : x+y = -(q:Int)) (r : z+u+v = (q:Int))
    (h1 : Adj x.natAbs y.natAbs l) (h2 : Adj (z+u).natAbs v.natAbs l) (h3 : Adj z.natAbs u.natAbs l)
    (s1 : (0<x ∧ y<0) ∨ (x<0 ∧ 0<y))
    (s2 : (0<z+u ∧ v<0) ∨ (z+u<0 ∧ 0<v))
    (s3 : (0<z ∧ u<0) ∨ (z<0 ∧ 0<u))
    (sep : [x,y,z+u,v,z,u].Nodup) :
    GrahamFor (2*m+1) [x,y,z,u,v] := by
  have g : Good m [x+y,z+u+v] (cycle m l) := by
    rw [p,r]
    exact reflected_good path cover
  obtain ⟨_,w⟩ := three_merges g (both_signs m h1 s1) (both_signs m h2 s2)
      (both_signs m h3 s3) rfl sep
  exact w.graham

#print axioms Chain.narrow
#print axioms from_path
end Graham.Pent
