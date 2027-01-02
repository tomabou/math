import NR15.Survey.Column
import NR15.Survey.Old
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

variable {B₀ : Deck F n}

theorem priced (scale : Mouth.Scale) (m : ℕ)
    (h : ∑ k ∈ E, Mouth.mass scale (Q k) * Volume.creditAt scale (Q k) ≤
      Volume.total scale n * m) :
    ∑ k ∈ E, Volume.clipped scale (Q k) ≤ 2 * m := by
  by_cases z : 0 < Volume.total scale n
  · apply Nat.le_of_mul_le_mul_left _ z
    rw [mul_sum,mul_left_comm]
    apply le_trans _ (Nat.mul_le_mul_left 2 h)
    rw [mul_sum]
    exact sum_le_sum (fun _ _ => Volume.cap_cover ..)
  apply le_trans _ (Nat.zero_le _)
  apply sum_nonpos
  intro k _
  exact (min_le_left _ _).trans ((Mouth.monotone (Set.subset_univ _)).trans
    (le_of_not_gt z))

theorem new_fee (h : Extracted n f g u) (v : Registry n x f) (w : Level.Sound n x)
    (m : Uniform g cap) (p : ∀ i, cap i = low (deck n x) i L)
    (t : Trail B₀ (deck n x) L) (c : ∀ i ∈ Z, μ i)
    (r : Volume.payments scale Z L ≤ Volume.total scale n * b) :
    ∑ k ∈ extant g μ cap, Volume.clipped scale (Q k) ≤
      2 * (b + Volume.total scale n * 2) := by
  apply priced
  rw [double_sum]
  apply le_trans (Volume.mono (fun i => new_column h v w m (p i) t c scale))
  rw [Volume.plus,mul_add]
  exact Nat.add_le_add r (le_of_eq (by
    simpa [Volume.total] using Volume.sum_set scale (Set.univ : Set (Fin n)) (Volume.total scale n * 2)))


end NR15.Root.High.Logbook
