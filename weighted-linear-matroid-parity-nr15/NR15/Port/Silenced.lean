import NR15.Port.Proofs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}
open NR15.Root.Weave NR53.Repair.Actual.Middle.Veil.Release
open NR53.Branched.Restitch NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Skew
variable [NeZero n]
set_option quotPrecheck false
open NR53.Repair.Actual NR15.Root
namespace Preview
variable (g : Preview M w L J S e d Y y κ τ α P A₀ A)
include g
local notation "μ₁" => (renew n κ y.2).refreshed
local notation "σ₁" => color e (leafBits n y)
local notation "π₁" => maskFee e (leafFees n y)
local notation "u₁" => shelf n d Y y κ
local notation "D₁" => (shortOutput (idle n y κ)).2


theorem zone : (raw α).full.zone = realm e := (raw_zone _).trans g.first.zone

theorem mask_eq (h : i ∈ (raw α).zone) (π : Fin n → ℤ) : π i = maskFee e π i :=
  (ite_eq_right (show ¬dummyRow e i from real_active e (g.zone ▸ h))).symm

theorem on_real (h : i ∈ (raw α).zone) :
    signs (leafBits n y) i = signs (σ₁) i :=
  (sign_eq (show i ∈ active e from real_active e (g.zone ▸ h))).symm

theorem encoded : Flip.Encodes y.1 (Spin.physical (forestForm A A₀)) (leafBits n y) := by
  obtain ⟨_,_,u⟩ := g.holds
  obtain ⟨C,s,_,b,_⟩ := u.form
  rw [g.first.reads,same_board b,show leafBits n y = s from funext b.color]
  exact b

theorem marked (h : Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
    (μ₁) π Q A₁ B) :
    Shelf.Ok (u₁) (raw α) (Own e) id (π₁) (maskFee e π) (σ₁) Q A₁ (mute e B) := by
  have f := g.wave
  refine ⟨rfl,.adjust h.tape (sign_odd _)
    (fun i a => ⟨g.mask_eq a _,g.mask_eq a _,g.on_real a,rfl⟩),
    h.length,f.uniform.congr (fun _ a => g.on_real a),silent_legal h.legal,silent_blank h.blank,
    ?_,g.identified.fees d y,g.identified.owner,f.virtual,own_fixed _,f.labels,
    raw_prices (pair_even g.first.pairs (mask_rates g.rates)) _,raw_lasts _ _ _,?_⟩
  · rw [mute_forest g.zone (ordinary h.tape.clean.build (raw_ground _))]
    apply silent_read g.identified g.low
    rw [h.board]
    exact g.encoded
  · rw [raw_zone,g.first.zone]
    exact fun _ a => own_out a

theorem reaches (h : Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
    (μ₁) π Q A₁ B) :
    BaseForm M J S (layout e) (Spin.physical (forestForm (mute e B) A₁)) := by
  rw [mute_forest g.zone (ordinary h.tape.clean.build (raw_ground _))]
  apply mute_base
  rw [h.board,g.first.reads]
  exact g.base

theorem scene (h : Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
    (μ₁) π Q A₁ B) :
    Scene M w L J (layout e) (raw α) id (π₁) (maskFee e π)
      (signs (σ₁)) Q A₁ (mute e B) (LinearEquiv.refl _ _) (π₁) := by
  have b := g.marked h
  refine ⟨g.first.space,b.tape.clean.build,sign_odd _,b.uniform,b.direct,?_,
    mask_rates g.rates,(g.reaches h).represents⟩
  intro i k
  rw [maskFee,maskFee,h.outside i k,g.first.out _ (by rwa [raw_zone] at k)]
  rfl

theorem updated :
    ∃ π Q A₁ B, Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
      (μ₁) π Q A₁ B := by
  have f := g.wave
  exact update_empty f.tape f.length f.fees f.uniform f.direct f.openAt g.wide

end Preview
end NR15.Port
