import NR15.Balance.Hold

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


def ceiling (c : Board) (s : Mem Bool) (w : Mem ℕ) :=
  tab 0 (extent c) fun i => if s i then i else min i (w i)

def Swapped (c : Board) (E : Finset ℕ) (s : Mem Bool) :=
  ∀ i ∈ cols c, s i = true ↔ i ∈ E

theorem normal_ceiling : Normal c (ceiling c mask w) := fun _ g => tab_out _ _ g
theorem quick_ceiling :
    Quick F (fun z : Board × Mem Bool × Mem ℕ => extent z.1)
      (fun z => ceiling z.1 z.2.1 z.2.2) :=
  Gate.tab_quick (n:=fun z : Board × Mem Bool × Mem ℕ => extent z.1)
    (z:=fun _ => 0) (f:=fun z => if z.1.2.1 z.2 then z.2 else min z.2 (z.1.2.2 z.2))
    (by circuit) (by circuit) (by circuit)

namespace Moves
variable (z : Moves b D c D' x y P E B Y)
include z

theorem before (v : Legal b D) (a₁ : i ∈ cols c) (t₀ : i ∉ E) :
    tip c D' i ≤ tip b D i := by
  by_contra! q
  obtain ⟨s₁,d₁⟩ := tip_lit ((Nat.zero_le _).trans_lt q)
  exact d₁ (z.silent s₁ a₁ t₀ (fun _ h l =>
    (v.final (z.tr a₁)).2 _ h (by omega)))

theorem upper_bound (v : Legal b D) (g : Tips b D w) (e : Swapped c E mask) :
    upper c D' (ceiling c mask w) := by
  intro i a₁
  rw [ceiling,tab_in _ _ (row.mp (Gate.sub _ a₁)).1]
  split
  · exact ⟨tip_le ..,le_rfl⟩
  next x₀ =>
    rw [g i (z.tr a₁)]
    exact ⟨le_min (tip_le ..) (z.before v a₁ (mt (e _ a₁).mpr x₀)),min_le_left ..⟩

theorem injection : Set.InjOn (chief b) (sites c) := by
  intro i v j g a₁
  have h₀ := sites_col v
  have h₁ := sites_col g
  have y := (z.copies i h₀ j h₁).mpr ((chief_eq (z.tr h₀) (z.tr h₁)).mp a₁)
  exact (chief_spec v).symm.trans (((chief_eq h₀ h₁).mpr y).trans (chief_spec g))

theorem switched_count : (sites c ∩ E).card ≤ (P ∩ cols b).card := by
  have v : (sites c ∩ E).image (chief b) ⊆ (P ∩ cols b).image (chief b) := by
    intro k a₁
    obtain ⟨i,g,rfl⟩ := mem_image.mp a₁
    have y := z.tr (sites_col (mem_inter.mp g).1)
    obtain ⟨j,u,_,e,_⟩ := z.switched.change _ y (mem_inter.mp g).2
    exact mem_image.mpr ⟨j,u,(chief_eq (mem_inter.mp u).2 y).mpr e⟩
  rw [← card_image_of_injOn (z.injection.mono
    (show (↑(sites c ∩ E) : Set ℕ) ⊆ sites c from fun _ h => (mem_inter.mp h).1))]
  exact (card_le_card v).trans card_image_le

theorem previous (Q : ℕ) :
    ∑ i ∈ sites c, credit Q b D (chief b i) ≤ bank Q b D := by
  rw [← sum_image z.injection]
  refine sum_le_sum_of_subset ?_
  intro i g
  obtain ⟨j,u,rfl⟩ := mem_image.mp g
  exact chief_mem (z.tr (sites_col u))
end Moves


end NR15.Gate
