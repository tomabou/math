import NR15.Flag.FringeShape

/-! The final physical roster realizes the shape with offset zero. -/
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
variable {x : Packet}  {p q : ℤ} {a b k l : ℕ} {r : Mem ℤ}

variable {D : Ledger F N L} {C : ℕ → Fin N → F} {V : ℕ → Finset L}


variable {y : Input} (v : Shape d D 0 (size y) C V (rate y) (start y) (stop y))
    (st : Stores d (old y)) (u : ∀ i < Bundle.count (old y), name (old y) i < base y)

include u in
theorem split_key (h : i < width y) : name (finish y) i < base y ↔ size y ≤ i := by
  by_cases t : i < size y
  · rw [(left t).1]
    omega
  have m : i-size y < Bundle.count (old y) := by unfold width at h; omega
  have r := (right m).1
  rw [Nat.add_sub_of_le (le_of_not_gt t)] at r
  exact iff_of_true (r.trans_lt (u _ m)) (le_of_not_gt t)

include u st in
theorem unique : Set.InjOn (name (finish y)) (range (Bundle.count (finish y))) := by
  intro i p j q h
  have a : i < width y := mem_range.mp p
  have b : j < width y := mem_range.mp q
  have t : size y ≤ i ↔ size y ≤ j := by rw [← split_key u a,← split_key u b,h]
  by_cases m : size y ≤ i
  · have v := t.mp m
    have a₁ : i-size y < Bundle.count (old y) := by unfold width at a; omega
    have b₁ : j-size y < Bundle.count (old y) := by unfold width at b; omega
    have r := (right a₁).1
    have s := (right b₁).1
    rw [Nat.add_sub_of_le m] at r
    rw [Nat.add_sub_of_le v] at s
    have w := st.unique (mem_range.mpr a₁) (mem_range.mpr b₁) (r.symm.trans (h.trans s))
    omega
  have b₁ := mt t.mpr m
  rw [(left (not_le.mp m)).1,(left (not_le.mp b₁)).1] at h
  exact Nat.add_left_cancel h

include v st u in
theorem stores : Stores D (finish y) := by
  have t : Bundle.count (finish y) = D.n :=
    (congrArg (size y+·) st.len).trans v.size.symm
  refine ⟨t,unique st u,?_,?_⟩
  · intro i
    rcases v.locate i with h|⟨j,h⟩
    · rw [(left h).2.1,(v.left i h).2.2.1]; rfl
    rw [(v.right i j h).2.2.1,h,(right (j.isLt.trans_eq st.len.symm)).2.1,st.color]
  intro i
  rcases v.locate i with h|⟨j,h⟩
  · rw [(left h).2.2.1,(v.left i h).2.2.2,Nat.zero_add]
  rw [(v.right i j h).2.2.2,h,(right (j.isLt.trans_eq st.len.symm)).2.2.1,st.price]

end Fringe
end NR15.Flag.Ordered.Bundle

