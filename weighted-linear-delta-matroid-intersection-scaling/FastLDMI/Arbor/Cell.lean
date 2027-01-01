import FastLDMI.Motion.Plan

/-!
# Array records for the persistent price forest

A snapshot holds array references. The branch tag is eliminated by
a finite case split. No primitive follows a chain of branches.
-/
open Matrix Sum
namespace FastLDMI.Arbor

structure Bed (V K : Type) where
  m : V → V
  q : V → ℤ
  B : Matrix V V K

inductive Twig (V K : Type) where
  | point
  | pair (L J : Matrix V V K)
  | fork (length : ℤ) (row : V → K) (low : Bed V K) (children : V → Twig V K)

structure Store (V K : Type) extends Bed V K where
  nodes : V → Twig V K


abbrev Payload (V K : Type) := ℤ × (V → K) × Bed V K × (V → Twig V K)

abbrev Cell (V K : Type) :=
  Unit ⊕ (Matrix V V K × Matrix V V K) ⊕ Payload V K

def unpack {V K : Type} : Twig V K → Cell V K
  | .point => inl ()
  | .pair R J => inr (inl (R,J))
  | .fork l f b a => inr (inr (l,f,b,a))

end FastLDMI.Arbor
