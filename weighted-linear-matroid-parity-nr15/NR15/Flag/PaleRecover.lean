import NR15.Flag.PaleNegative
import NR15.Flag.MixStorage
/-! Compiling all old-arm coefficients and all dark-to-white
fringe contacts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

theorem selected_at {q : Bundle.Packet} {j : ℕ} (m : j ∈ Tile.names (selected q)) :
    ∃ i < Bundle.count q, Bundle.black q i = true ∧ name q i = j := by
  obtain ⟨k,h,rfl⟩ := mem_image.mp m
  have v := (enumerate_spec (Bundle.black q) (Bundle.count q)).valid k (mem_range.mp h)
  exact ⟨_,v.1,v.2,(Mix.applyIds_at (e:=positions q) (mem_range.mp h)).symm⟩

variable {a b : Ticket F} {P : Mem ℕ}
theorem recover_table
    (h : b.2.2 = recover (a,b.1.2.1,P))
    (f : Set.InjOn (b.1.2.1 ∘ P) (Tile.names a.1.1))
    (p : b.2.1.1.1 = a.2.1.1.1)
    (safe : ∀ i < Bundle.count a.2.1.1.1, name a.2.1.1.1 i ≠ b.1.2.2)
    (u : i ∈ Tile.names a.1.1) (v : P i ∈ Tile.names b.1.1) :
    table b (P i) = table a i := by
  funext j
  have z : table a i b.1.2.2 = 0 := by
    rw [table,takeRows,Tile.value]
    split
    next w =>
      obtain ⟨l,e,_,x⟩ := selected_at w.2
      exact (safe l e x).elim
    rfl
  have d : b.2.2 (b.1.2.1 (P i)) b.1.2.2 = 0 := by rw [h,recover_at u f,z,neg_zero]
  rw [table,takeRows,Tile.value]
  split
  next w =>
    dsimp only [align,contact]
    rw [d,mul_zero,zero_sub,h,recover_at u f,neg_neg]
  next w =>
    rw [table,takeRows,Tile.value]
    dsimp only [align] at w
    rw [p] at w
    exact (if_neg (show ¬ (i ∈ Tile.names a.1.1 ∧ j ∈ Tile.names (selected a.2.1.1.1)) from
      fun u => w ⟨v,u.2⟩)).symm

end NR15.Flag.Aux.Brine
