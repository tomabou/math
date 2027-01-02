import NR15.Survey.All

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


variable {Xty : Type} {src : Meter.Source F n} {tar : Target F Xty n}
  {book : Mem Chain.Strip} {key : Mem ℕ} {u₀ u₁ : Bank.Old F n} {b₀ b₁ : Bank.New F n}
  {fare : ℕ}

def uncharged (n : ℕ) (f g : Replace.Packet F) (scale : Mouth.Scale)
    (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  (∑ k ∈ extant f μ cap, Mouth.mass scale (Old.area n f k)) +
    ∑ k ∈ extant g μ cap, Volume.clipped scale (Old.area n g k)

theorem fees [NeZero n] (r : Regrade.Recovery src tar book u₀ u₁ b₀ b₁ k t key fare)
    (v : Registry n b₀.state f) (w : Registry n b₁.state f')
    (q : Level.Sound n b₁.state) (h : Extracted n f' g u)
    (a : Floors f g (fun i : Fin n => key i.val) 3)
    (z : Reach.Cover src Z) (c : ∀ i ∈ Z, μ i) (N H J : ℕ) (b : src.scale.2.2 = 2*H) :
    uncharged n f g src.scale μ (fun i => key i.val) ≤ 16 * (fare + Deposit.cost src N H J) := by
  obtain ⟨L,hw,ch,miss,r,g₀,d,p⟩ := r.steps
  have e := (r.backwards (Deposit.final r.top)).course
  rw [List.append_nil] at e
  have x := old_fee v a.start g₀ e.trail src.scale μ
  have y := Volume.survey_all r Z
  rw [show 2 * (Volume.total src.scale n * src.scale.2.2) * miss Z =
      Volume.total src.scale n * (2 * src.scale.2.2 * miss Z) by ring,
      ← mul_add] at y
  have j := new_fee h w q a.last g₀ e.trail c y
  apply le_trans (Nat.add_le_add x j)
  have u₀ : 4 * Volume.total src.scale n ≤ 4 * Deposit.weight src * Deposit.depth src :=
    Nat.le_mul_of_pos_right _ (by unfold Deposit.depth;omega)
  have u₁ := Nat.mul_le_mul_left H (d Z z)
  rw [b,show 2 * (2 * H) * miss Z = 4 * (H * miss Z) by ring]
  unfold Deposit.cost Deposit.extra
  omega


end NR15.Root.High.Logbook
