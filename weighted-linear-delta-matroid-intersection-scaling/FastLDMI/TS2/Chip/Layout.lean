import FastLDMI.TS2.Chip.Cut

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

/-- Local axes.  The only large array has one row per input axis
and a column for each retained arm. -/
structure Layout (V K : Type) (n : ℕ) where
  m : ℕ
  l : ℕ
  r : ℕ
  outer : Fin m → V
  core : Fin l → V
  keep : Fin r → V
  mix : Fin n → Fin r → K

structure Fits (s : Slots V) (h : V) (B : Matrix V V K) (f : V → K) (w : V → ℕ)
    (a : Fin n → V) (z : Layout V K n) (R : Finset V) (β : Matrix V V K)
    : Prop extends Skeleton s h R w B f β where
  side : Dense s h z.outer
  region : Function.Injective z.core
  full : univ.image z.core = Core s h R
  arms : Function.Injective z.keep
  kept : univ.image z.keep = R
  count : z.r ≤ z.m+2
  table : ∀ i j, z.mix i j = β (a i) (z.keep j)

variable {a : Fin n → V} {z : Layout V K n} {β : Matrix V V K}

namespace Fits
variable (g : Fits s h B f w a z R β)
include g

theorem small : z.m = (Rim s h).card := by
  rw [←g.side.2,card_image_of_injective _ g.side.1,card_univ,Fintype.card_fin]

theorem large : z.l = (Core s h R).card := by
  rw [←g.full,card_image_of_injective _ g.region,card_univ,Fintype.card_fin]

theorem minor : z.r = R.card := by
  rw [←g.kept,card_image_of_injective _ g.arms,card_univ,Fintype.card_fin]

theorem tight : z.l = z.m + z.r := by
  rw [g.large,g.small,g.minor,Core,card_union_of_disjoint]
  exact disjoint_left.mpr fun i x y => g.fresh _ y x

theorem roof : z.l ≤ 2*z.m+2 := by rw [g.tight];have := g.count;omega

theorem positive : 0 < z.m :=
  g.small.symm ▸ card_pos.mpr ⟨h,mem_rim.mpr (.inr rfl)⟩

theorem within : z.l ≤ Fintype.card V := g.large.le.trans (card_le_univ _)

theorem enough : 0 < z.l := g.tight.symm ▸ Nat.add_pos_left g.positive _

theorem mem : x ∈ Core s h R ↔ ∃ j, z.core j = x := by
  rw [←g.full];simp

theorem includes : x ∈ R ↔ ∃ j, z.keep j = x := by
  rw [←g.kept];simp

end Fits

end Chip

end
end FastLDMI.TS2
