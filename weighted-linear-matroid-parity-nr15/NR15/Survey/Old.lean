import NR15.Survey.Areas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}


variable {B₁ : Deck F n}

theorem old_columns (v : Registry n x f) (m : Uniform f cap)
    (r : cap i = low B₁ i L) (μ : Fin n → Prop) :
    (parts f (extant f μ cap) i).card ≤ width (deck n x) B₁ L i + 2 := by
  have b : count f i U = Ridge.high (Ridge.deck n x) i := v.height i
  rw [Ridge.width,← r,← b]
  exact card_cap f _ i (fun _ h => (part h).2.2) (fun _ h => part_bound m h)
    (fun _ h => inc (part h).2.2 (part h).1)

theorem old_fee (v : Registry n x f) (m : Uniform f cap)
    (r : ∀ i, cap i = low B₁ i L) (w : Trail (deck n x) B₁ L)
    (scale : Mouth.Scale) (μ : Fin n → Prop) :
    ∑ k ∈ extant f μ cap, Mouth.mass scale (P k) ≤
      Volume.fallen scale L + Volume.total scale n * 2 := by
  have p := double_sum (n:=n) scale f (extant f μ cap) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at p
  rw [p]
  apply le_trans (Volume.mono (fun i => old_columns v m (r i) μ))
  rw [Volume.plus]
  exact Nat.add_le_add (Volume.width_le scale w) (le_of_eq (by
    simpa [Volume.total] using Volume.sum_set scale (Set.univ : Set (Fin n)) 2))


end NR15.Root.High.Logbook
