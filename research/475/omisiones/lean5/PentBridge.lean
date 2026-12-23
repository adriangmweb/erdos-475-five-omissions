import PentFree

namespace Graham.Pent
open Mirror

variable {a b c d n q x g s h r : Nat} {e v : List Nat}

theorem Adj.swap (l : Adj a b e) : Adj b a e := Or.symm l

theorem Adj.left (l : Adj a b e) (f : List Nat) : Adj a b (e++f) :=
  Or.imp (·.left f) (·.left f) l

theorem Adj.right (l : Adj a b e) (f : List Nat) : Adj a b (f++e) :=
  Or.imp (·.right f) (·.right f) l

theorem Adj.turn (l : Adj a b e) : Adj a b e.reverse :=
  Or.symm (Or.imp (·.reverse) (·.reverse) l)

theorem Adj.map (l : Adj a b e) (f : Nat → Nat) : Adj (f a) (f b) (e.map f) :=
  Or.imp (·.map f) (·.map f) l

theorem Adj.scale (l : Adj (n-a) (n-b) e) (u : a ≤ n) (w : b ≤ n) :
    Adj a b (e.map (fun i => n-i)) := by
  have t := l.map (fun i => n-i)
  rwa [show n-(n-a)=a by omega,show n-(n-b)=b by omega] at t

theorem mirror_range (n : Nat) :
    ((List.range n).map (fun i => n-i)).Perm (List.range' 1 n) := by
  have u : ((List.range n).map (fun i => n-i)).Nodup := by
    apply map_injective List.nodup_range
    intro x hx y hy eq
    rw [List.mem_range] at hx hy
    omega
  have d : (List.range' 1 n).Nodup := List.nodup_range' _
  rw [List.perm_ext_iff_of_nodup u d]
  intro y
  rw [List.mem_map,List.mem_range']
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [List.mem_range] at h
    exact ⟨n-x-1,by omega,by omega⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨n-(1+1*i),List.mem_range.mpr (by omega),by omega⟩

theorem magnitudes (all : ((n-q)::e).Perm (List.range n)) (limit : q ≤ n) :
    (q::(n+1)::e.map (fun i => n-i)).Perm (List.range' 1 (n+1)) := by
  have mapped := (all.map (fun i => n-i)).trans (mirror_range n)
  rw [List.map_cons,show n-(n-q)=q by omega] at mapped
  rw [List.range'_concat,show 1+1*n=n+1 by omega]
  exact (List.Perm.swap _ _ _).trans ((mapped.cons _).trans (List.perm_append_comm (l₁:=[n+1])))

structure Route (n q : Nat) (e : List Nat) : Prop where
  walk : ∃ a b v, Cable a b v e ∧ v.Nodup ∧ ∀ x ∈ v, x ≤ n
  cover : ((n-q)::e).Perm (List.range n)
  limit : q ≤ n

theorem Route.solve {x y z u w : Int}
    (l : Route n q e) (p : x+y = -(q:Int)) (t : z+u+w = (q:Int))
    (h1 : Adj (n-x.natAbs) (n-y.natAbs) e)
    (h2 : Adj (n-(z+u).natAbs) (n-w.natAbs) e)
    (h3 : Adj (n-z.natAbs) (n-u.natAbs) e)
    (s1 : (0<x ∧ y<0) ∨ (x<0 ∧ 0<y))
    (s2 : (0<z+u ∧ w<0) ∨ (z+u<0 ∧ 0<w))
    (s3 : (0<z ∧ u<0) ∨ (z<0 ∧ 0<u))
    (sep : [x,y,z+u,w,z,u].Nodup)
    (bd : x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ (z+u).natAbs ≤ n ∧ w.natAbs ≤ n ∧
          z.natAbs ≤ n ∧ u.natAbs ≤ n) :
    GrahamFor (2*(n+1)+1) [x,y,z,u,w] := by
  obtain ⟨a,b,v,path,dup,inside⟩ := l.walk
  have small := path.narrow (m:=n+1) dup (fun i hi => Nat.lt_succ_of_le (inside i hi))
  exact from_path small (magnitudes l.cover l.limit) p t
    (h1.scale bd.1 bd.2.1) (h2.scale bd.2.2.1 bd.2.2.2.1) (h3.scale bd.2.2.2.2.1 bd.2.2.2.2.2)
    s1 s2 s3 sep

#print axioms Route.solve
end Graham.Pent
