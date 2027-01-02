import NR15.Flag.FringeStore

/-! Labels of the prefix are independent additions. Existing labels and
queries on old arms are read unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

namespace Fringe
variable {x : Packet} {u : Bool}  {k l : ℕ} {r : Mem ℤ}

variable {D : Ledger F N L} {C : ℕ → Fin N → F} {V : ℕ → Finset L}


variable {y : Input} (v : Shape d D 0 (size y) C V (rate y) (start y) (stop y))
   {tag : L → ℕ} {A B : TagTree.Array} (h : Resides d (old y) tag A (base y) k)
   (a : TagTree.Agrees A B (base y))
   (c : ∀ j < size y, TagTree.Valid B (base y+size y) (base y+j)
     ((V j).image tag) (2 + l)) (b : k ≤ l)

include v h a c b in
theorem resides : Resides D (finish y) tag B (base y+size y) l := by
  have u : ∀ i < Bundle.count (old y), name (old y) i < base y :=
    fun i t => h.bound ⟨_,t.trans_eq h.len⟩
  refine ⟨stores v h.toStores u,?_,?_⟩
  · intro i
    rcases v.locate i with w|⟨j,w⟩
    · rw [(left w).1]; exact Nat.add_lt_add_left w _
    rw [w,(right (j.isLt.trans_eq h.len.symm)).1]
    exact (h.bound j).trans_le (Nat.le_add_right _ _)
  intro i
  rcases v.locate i with w|⟨j,w⟩
  · rw [(left w).2.2.2,(v.left i w).2.1,Nat.zero_add]
    exact c _ w
  rw [(v.right i j w).2.1,w,(right (j.isLt.trans_eq h.len.symm)).2.2.2]
  exact (h.trace j).grow a (Nat.le_add_right _ _) (Nat.add_le_add_left b _)

include v in
theorem shows (st : Stores d (old y)) {φ : Module.Dual F (Fin N → F)} {M : Mem F}
    (p : Shows d (old y) φ u M)
    (t : u = false → ∀ i < size y, M (base y+i) = φ (C i)) :
    Shows D (finish y) φ u M := by
  intro i e
  rcases v.locate i with w|⟨j,w⟩
  · rw [wanted,(left w).2.1] at e
    rw [(v.left i w).1,Nat.zero_add,(left w).1]
    exact t (e.resolve_right (by decide)) _ w
  have b := right (j.isLt.trans_eq st.len.symm)
  rw [w,wanted,b.2.1] at e
  rw [(v.right i j w).1,w,b.1]
  exact p _ e

end Fringe
end NR15.Flag.Ordered.Bundle

