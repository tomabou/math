import NR15.Tier.ArQuota
import NR15.Tier.ArSweep
import NR15.Tier.SgFinal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

open NR15.Handoff
variable {e : Bool} {X : Grid F × Grid F}
  {R : ℕ → Matrix (Fin n) (Fin n) F} {V₀ : ℕ → Grid F × Grid F}

theorem drive_twin (w : Handoff.Twin d n K (V₀ 0))
    (f : ∀ t < l, ∀ K : Matrix (Fin n) (Fin n) F, Handoff.Twin d n K (V₀ t) →
      Handoff.Twin d n (transport (drive e (R (Height.pos e l t))) K) (V₀ (t+1))) :
    Handoff.Twin d n (transport (drive e (series R l)) K) (V₀ l) := by
  cases e
  · suffices g : ∀ k ≤ l, Handoff.Twin d n (transport (series R k)⁻¹ K) (V₀ k) from g l le_rfl
    intro k b₀
    induction k with
    | zero => simpa [series,transport_one] using w
    | succ k ih =>
      rw [series_step,Matrix.mul_inv_rev,← transport_comp]
      exact f k b₀ _ (ih (Nat.le_of_succ_le b₀))
  suffices g : ∀ k ≤ l, ∀ J : Matrix (Fin n) (Fin n) F, Handoff.Twin d n J (V₀ (l-k)) →
      Handoff.Twin d n (transport (series R k) J) (V₀ l) from
    g l le_rfl K (by rwa [Nat.sub_self])
  intro k b₀
  induction k with
  | zero =>
    intro J u
    rw [show series R 0 = 1 from rfl,transport_one]
    exact u
  | succ k ih =>
    intro J u
    have p := f (l-(k+1)) (by omega) J u
    rw [show Height.pos true l (l-(k+1)) = k from
      (by change l-(l-(k+1)+1) = k;omega),show l-(k+1)+1 = l-k by omega] at p
    rw [series_step,← transport_comp]
    exact ih (Nat.le_of_succ_le b₀) _ p

def act (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (q : ℕ) :=
  Spur.response n d H (bandPacket n κ D p₀ m q) m e

def response (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (X : Grid F × Grid F) :=
  scan X (fun t => act n d H κ D p₀ m e (Height.pos e (logFactor n+1) t)) (logFactor n+1)

theorem Given.apply (h : Given n d N H Q κ D p₀ μ m) (e : Bool)
    (w : Handoff.Twin d n K X) :
    Handoff.Twin d n (transport (drive e (Shoal.charged κ μ)) K)
      (response n d H κ D p₀ m e X) := by
  rw [h.ordered_product]
  exact drive_twin (V₀:=scan X (fun t => act n d H κ D p₀ m e
    (Height.pos e (logFactor n+1) t))) w fun _ _ _ v =>
      ((h.layers_ok _).engine h).apply e v

end NR15.Hull

