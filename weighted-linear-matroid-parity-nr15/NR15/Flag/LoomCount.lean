import NR15.Flag.LoomEdge

/-! At a fixed scale, the total inner widths are bounded by
twice the number of constant intervals across all stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

def tiles (x : Board F) (w : ℕ) := rows x / w
def used (y : Group F) := (range (steps y.1)).filter fun t => use y t = true
def inner (y : Group F) := (used y).card
def intervals (x : Board F) := ∑ t ∈ range (steps x), #(edges x t)

theorem short (y : Group F) : inner y ≤ steps y.1 :=
  (card_filter_le ..).trans_eq (card_range _)

theorem places (u : 0 < w) (v : fits (x,w,k) t) : k < tiles x w := by
  apply (Nat.le_div_iff_mul_le u).mpr
  rw [mul_comm]
  exact Dyad.fits u (fun _ h => h.1) v.1

theorem changes_le (d : 0 < w) (t : ℕ) :
    #((range (tiles x w)).filter fun k => use (x,w,k) t) ≤ 2 * #(edges x t) := by
  let y := (edges x t).image fun i => i/(2*w)
  let g := fun k : ℕ => (k % 2,k/2)
  have h : #(range 2 ×ˢ y) ≤ 2 * #(edges x t) := by
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ card_image_le
  apply le_trans _ h
  apply card_le_card_of_injOn g
  · intro k a
    obtain ⟨j,p,v⟩ := changes d (use_iff.mp (mem_filter.mp a).2)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_image.mpr ⟨j,p,(inside_iff (by omega : 0 < 2*w)).mp v⟩⟩
  intro i _ j _ q
  simp only [g,Prod.mk.injEq] at q
  omega

theorem density (d : 0 < w) (x : Board F) :
    ∑ k ∈ range (tiles x w), inner (x,w,k) ≤ 2 * intervals x := by
  unfold inner used intervals
  dsimp only
  simp only [card_filter]
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun t _ => by simpa only [card_filter] using changes_le (x:=x) d t

end NR15.Flag.Loom
