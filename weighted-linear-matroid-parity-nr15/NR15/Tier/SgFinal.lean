import NR15.Tier.SfBand
import NR15.Tier.McTwin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

variable {e : Bool} {X Y : Grid F}
open NR53.Skew NR15.Handoff

variable {U : Grid F × Grid F}

def sweep (n a b H : ℕ) (κ : Replace.Packet F) (y : Schedule) (w : Mem ℤ)
    (e : Bool) (X : Grid F) :=
  if decide (0 < a) then repeatMotion e (logFactor n+1) (execute κ w y H a b e) X else X

def response (n d H : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (e : Bool)
    (U : Grid F × Grid F) : Grid F × Grid F :=
  let y := plan n κ m
  let w := times κ y
  let A := sweep n d n H κ y w e U.1
  let B := sweep n n d H κ y w e (Transmit.mirror n d A)
  (Transmit.mirror d n B,B)

namespace Engine
variable (h : Engine n d N H Q κ μ m)
include h

theorem sweep_ok (z : Labels n κ μ y) (j : Profile n d a b) (i : Table a b K X) :
    Table a b (drive e (Shoal.charged κ μ) * K)
      (sweep n a b H κ y (times κ y) e X) := by
  unfold sweep
  split
  · next g =>
      rw [h.arranged z]
      exact repeat_correct i fun _ _ _ _ p => h.execution z j (of_decide_eq_true g) p
  next p =>
    intro i _ r _
    exact False.elim (p (decide_eq_true (Nat.zero_lt_of_lt r)))

theorem apply (e : Bool) (w₀ : Handoff.Twin d n K U) :
    Handoff.Twin d n (transport (drive e (Shoal.charged κ μ)) K) (response n d H κ m e U) := by
  have l := h.sweep_ok (e:=e) h.labels (Profile.left h.rows) w₀.fst
  have r := h.sweep_ok (e:=e) h.labels (Profile.right h.rows) (Transmit.turn_table l)
  have b := Transmit.turn_table r
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at b
  exact ⟨b,by
    change Table n d ((drive e (Shoal.charged κ μ) * K) * (drive e (Shoal.charged κ μ))ᵀ)ᵀ _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    exact r⟩

end Engine

theorem Given.apply (h : Given n d N H Q κ μ m) (e : Bool) (w₀ : Handoff.Twin d n K U) :
    Handoff.Twin d n (transport (drive e (Shoal.charged κ μ)) K) (response n d H κ m e U) :=
  h.engine.apply e w₀

end NR15.Spur

