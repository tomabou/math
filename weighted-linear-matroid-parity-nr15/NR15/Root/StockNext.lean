import NR15.Root.StockWorld

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

theorem rank_le (r : Slots.Weak rank a b) (i : J) : rank i (a i) ≤ rank i (b i) :=
  (r i).elim (fun x => le_of_eq (congrArg _ x.symm)) le_of_lt

theorem stock_mono (g : Slots.First rank o) (r : Slots.Weak rank a b)
    (s : Z ⊆ W) : stock rank o b Z ⊆ stock rank o a W := by
  intro x
  simp only [in_stock]
  rcases x with (((k|i)|⟨i,y⟩)|⟨i,y⟩)
  · exact Or.imp (fun h => s h) (fun y => y)
  · exact Or.imp (fun h => Classical.byContradiction fun m => g.keep r i m h) (fun y => y)
  · exact Or.imp (fun h => lt_of_le_of_lt (rank_le r i) h) (fun y => y)
  rintro (⟨p,h⟩|h)
  · change y = b i at h
    subst y
    rcases r i with t|t
    · exact .inl ⟨t ▸ p,t⟩
    exact .inr t
  exact .inr (lt_of_le_of_lt (rank_le r i) h)

theorem stock_off (g : Slots.First rank o) (r : Slots.Weak rank a b)
    (s : Disjoint U Z) : Disjoint (next o a b U) (stock rank o b Z) := by
  rw [disjoint_left]
  intro x u w
  rcases mem_next.mp u with ⟨i,p,rfl|rfl⟩|⟨k,p,rfl⟩
  · rw [pivot,in_stock] at w
    split at w
    next t => exact p (t.symm.trans (w.resolve_right (fun x => x)))
    next t =>
      rcases w with ⟨_,u⟩|x
      · exact p u
      exact (not_lt_of_ge (rank_le r i)) x
  · exact (lt_irrefl _) (at_tip.mp w)
  exact disjoint_left.mp s p (at_unit.mp w)

theorem stock_flush (g : Slots.First rank o) (alt : Alt M)
    (j : Nonsingular (augmented M) (used o a U))
    (r : Slots.Weak rank a b) (p : Nonsingular (remaining M o a U) (next o a b Z))
    (s : Disjoint U Z) :
    Hollow.Flush (remaining M o a U) (next o a b Z)
      (remaining M o b (U ∪ Z)) (stock rank o b (W \ (U ∪ Z))) := by
  apply flushing alt (g.keep r) s j p
  rw [disjoint_union_left]
  constructor
  · have w : Slots.Weak rank o a := fun i =>
      or_iff_not_imp_left.mpr (fun m => g i _ (Ne.symm m))
    exact stock_off g w (disjoint_left.mpr fun _ x y =>
      (mem_sdiff.mp y).2 (mem_union_left _ x)) |>.mono_right (stock_mono g r (Subset.refl _))
  exact stock_off g r (disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_union_right _ x))

end NR15.Root.Board
