import Rank2.Forest.Challenge

/-! Shared order for activation and post-merge line scans. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Circuit
open scoped Classical
variable {m p : ℕ} {I : Type} [Fintype I] {A : Wire}

/-- For an admissible panel the columns have increasing pivot indices.
Even if the old index type is a nested disjoint union, neither its
construction nor an arbitrary enumeration of it affects the execution. -/
def schedule (e : I → Fin p) : Fin (Fintype.card I) ≃ I :=
  if h : ∃ f : Fin (Fintype.card I) ≃ I, StrictMono (e ∘ f)
  then h.choose else (Fintype.equivFin I).symm

def arrange (e : I → Fin p) (r : Bank A (Line m) I) :
    Bank A (Line m) (Fin (Fintype.card I)) :=
  fun i j => r i (schedule e j)

def map (e : I → Fin p) := e ∘ schedule e


end Rank2.Forest.Rebuild
