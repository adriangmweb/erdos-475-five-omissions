import PentFamily

namespace Graham.Pent.Meter
namespace Guards
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def hard541 : V5 := ⟨1,9,76,189,266⟩
private def hard577 : V5 := ⟨1,39,69,214,254⟩

/-- Deleting either one of the two words must make the corresponding
modular test fail. The other word cannot certify it. -/
theorem indispensable :
    passes finalCases 541 hard541 = true ∧
    passes finalCases.tail 541 hard541 = false ∧
    passes finalCases 577 hard577 = true ∧
    passes (finalCases.take 1) 577 hard577 = false := by
  decide +kernel

/-- A rank drop at 569 produces a degenerate integral direction but
its plane contains a point with five distinct nonzero magnitudes. -/
theorem rank_drop :
    let a := (⟨0,2,3,0,1⟩ : V5)
    let b := (⟨13,0,0,2,13⟩ : V5)
    let f := (⟨17,17,0,2,0⟩ : V5)
    let z := (⟨125,-196,-249,-250,1⟩ : V5)
    let v := contract (blade a b) f
    !van v ∧ content v % 569 = 0 ∧ regular (primitive v (content v)) = false ∧
    regular z = true ∧ z.toList.sum % 569 = 0 ∧
    a.dot z % 569 = 0 ∧ b.dot z % 569 = 0 ∧ f.dot z % 569 = 0 ∧
    passes [] 569 z = true := by
  decide +kernel

/-- Two exceptions to the gate tests are recovered by the short lift. -/
theorem rescued :
    let z := (⟨1,17,276,291,553⟩ : V5)
    let w := (⟨1,3,256,313,569⟩ : V5)
    pairs.any (fun j => probes 569 (pair j z)) = false ∧
    pairs.any (fun j => probes 571 (pair j w)) = false ∧
    lowMass 569 z = true ∧ lowMass 571 w = true := by
  decide +kernel

theorem divisor_guards :
    let a : Sieve := #[[],[],[521,523]]
    eachDivisor a 2 (fun p => p != 523) = false ∧
    eachDivisor a 3 (fun _ => true) = false ∧
    eachDivisor a 0 (fun _ => true) = false ∧
    eachDivisor a 2 (fun p => p == 521 || p == 523) = true := by
  decide +kernel

/-- Both projective planes containing the singular points missed by the gate
tests are checked in full, with no exceptional words or compiled evaluation. -/
theorem critical_planes :
    let a := (⟨0,2,3,0,1⟩ : V5)
    let b := (⟨13,0,0,2,13⟩ : V5)
    let c := (⟨2,1,0,6,1⟩ : V5)
    let d := (⟨-6,5,5,0,-6⟩ : V5)
    let f := (⟨9,9,0,-2,0⟩ : V5)
    let z := (⟨-270,-271,-166,135,1⟩ : V5)
    let v := contract (blade c d) f
    !van v ∧ content v % 571 = 0 ∧
    regular z = true ∧ z.toList.sum % 571 = 0 ∧
    c.dot z % 571 = 0 ∧ d.dot z % 571 = 0 ∧ f.dot z % 571 = 0 ∧
    (pairs.any fun j => probes 571 (pair j z)) = false ∧
    collapse (prep [] 0) (blade a b) 569 = true ∧
    collapse (prep [] 0) (blade c d) 571 = true := by
  decide +kernel

#print axioms critical_planes
#print axioms indispensable
#print axioms rank_drop
#print axioms rescued
#print axioms divisor_guards
end Guards
end Graham.Pent.Meter
