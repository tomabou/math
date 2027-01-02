import NR15.Exception.StagePay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


theorem pay_stage (d₁ : 0 < δ)
    (z : ∀ i, Fits (n₀ i) (d₀ i) (N₀ i) (H₀ i) (b₀ i) (Q₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i))
    (t : ∀ i, t₀ i < (f i).1) (x : ι → Grid F) :
    Paid F (fun i => send (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (t₀ i) (x i))
      (fun i => stage (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (t₀ i) (x i))
      (fun i => charge δ (N₀ i) (H₀ i) (b₀ i) (n₀ i) (f i) (m₀ i) (w₀ i) (t₀ i)) := by
  let J := fun i => send (n₀ i) (b₀ i) (a₀ i) (l₀ i) (f i) (m₀ i) (w₀ i) (t₀ i) (x i)
  let T := fun i => charge δ (N₀ i) (H₀ i) (b₀ i) (n₀ i) (f i) (m₀ i) (w₀ i) (t₀ i)
  have b : Budget T := fun i => (z i).pos δ _
  have h (i) : (N₀ i:ℝ) ≤ T i := (z i).enough .. 
  have r : Paid F J J T := Paid.input
  have u := r.fst.fst.snd
  have y := pay_first (t₀:=t₀) b r.fst.snd u.fst (fun i =>
    (Nat.cast_le.mpr ((t i).le.trans (z i).limits.2.2.2.1)).trans (h i)) u.snd.snd
  unfold stage
  refine Paid.choose b y ?_ Paid.input.snd
  refine pay_section d₁ (fun i : {i // first (f i) (w₀ i) (t₀ i)} => z i) (fun i => t i) (fun i => x i) (b.pull Subtype.val)
    (fun i => h i) ?_
  intro i
  unfold charge
  rw [ite_eq_left i.property]
  exact le_add_of_nonneg_left (by positivity)


end NR15.Exception.Crew
