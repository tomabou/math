import GMP.Panels.Window

/-!
# Preparing the three fixed positions of a scan

The first position varies through the list and is always virtual.
Only the remaining three positions may require a cofactor. Prepare
them once, before starting the scan. The temporary invariant is
local to this precise face, including its flags and orientation.
-/

namespace GMP.Panels.Commit

open GMP.Cost

structure Staged (S : Type) where
  entry : Entry S
  prime : Routine Bit (S × Face Spot) S

variable {S : Type} {n : ℕ}

def Preloaded (w : Face (Index n)) (i : Index n) : Prop :=
  i.1 = false ∨ i = w.2.2.1 ∨ i = w.2.2.2.1 ∨ i = w.2.2.2.2

structure Primed (E : Staged S) (F G : Funds S) (h : ℕ) (w : Face (Index n)) : Prop where
  price : G.price = F.price
  load : ∀ s, F.valid s →
    let z := E.prime.run (s,Face.recode address w)
    G.valid z.1 ∧ z.2 + G.credit z.1 ≤ F.credit s + F.price*h
  forget : ∀ s, G.valid s → F.valid s ∧ F.credit s ≤ G.credit s

end GMP.Panels.Commit

