import PentMeter

namespace Graham.Pent.Meter

def probable (p : Nat) : Bool :=
  ! (List.range' 2 149).any (fun d => p%d == 0)

def pool : List Nat := (List.range' 510 21980).filter probable

abbrev Sieve := Array (List Nat)

def mark (p : Nat) (a : Sieve) :=
  (List.range' 1 ((a.size-1)/p)).foldl (fun w i =>
    w.modify (p*i) (p :: ·)) a

def sieve (size : Nat) : Sieve :=
  pool.foldl (fun w p => mark p w) (Array.replicate size [])

@[inline] def eachDivisor (s : Sieve) (d : Nat) (F : Nat → Bool) : Bool :=
  0 < d && d < s.size && (s[d]?.getD []).all F

structure Case where
  s : Sieve
  es : Exceptions

def prep (es : Exceptions) (limit : Nat) : Case := ⟨sieve (limit+1), es⟩

end Graham.Pent.Meter
