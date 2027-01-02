import NR15.Port.Silenced
import NR15.Port.Directory
import NR15.Chart.Transport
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


theorem area_eq (k : Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
    (μ₁) π Q A₁ B) (i j : Fin n) (u : ¬dummyRow e i) (v : ¬dummyRow e j) :
    readable n (u₁).1.1 i j = readable n y i j := by
  rw [same_board (g.marked k).values,mute_forest g.zone (ordinary k.tape.clean.build (raw_ground _)),
    ← g.first.reads,← k.board]
  exact mute_keep (H:=forestForm B A₁) (τ:=e) (i:=i) (k:=j) u v

theorem recorded (k : Renewed id (leafFees n y) τ (leafBits n y) (raw α) A₀ A κ
    (μ₁) π Q A₁ B) {D : Chart.Marks F}
    (h : Chart.Recorded M J (layout e) y D) :
    Chart.Recorded M J (layout e) (u₁).1.1 D := by
  obtain ⟨U,b,u⟩ := h
  exact ⟨U,b,u.omitAux (g.area_eq k)⟩

theorem levels (sz : (Bands.rowSet n y.1.2.1).card = d) :
    (D₁).1.1 ≤ 4*d+2 := by
  have a := g.openInput.result.2
  change (D₁).1.1 ≤ 4*(Bands.rowSet n y.1.2.1).card+2+0 at a
  rwa [sz,add_zero] at a

omit g in
theorem count : (u₁).old.1 = κ.1 := rfl

theorem bounded : Fintype.card {i : Fin n // (σ₁) i = true} ≤ d := by
  let f : {i : Fin n // (σ₁) i = true} → Fin d := fun i =>
    ⟨i.val.val,g.low i.val (color_on e _ _ i.property).2⟩
  have b : Function.Injective f := by
    intro a b t
    exact Subtype.ext (Fin.ext (congrArg (@Fin.val d) t))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f b

theorem correct {D : Chart.Marks F} (h : Chart.Recorded M J (layout e) y D) :
    ∃ q Q A₁ B, Shelf.Ok (u₁) (raw α) (Own e) id (π₁) q (σ₁) Q A₁ B ∧
      Pivot.Stored n (raw α) (π₁) (σ₁) (μ₁) (D₁).1 (D₁).2 (u₁).board.2.1 ∧
      Scene M w L J (layout e) (raw α) id (π₁) q (signs (σ₁)) Q A₁ B
        (LinearEquiv.refl _ _) (π₁) ∧ Clear (raw α) (π₁) (σ₁) B ∧
      Chart.Recorded M J (layout e) (u₁).1.1 D := by
  obtain ⟨q,Q,A₁,B,u⟩ := g.updated
  exact ⟨_,_,_,_,g.marked u,g.stored (g.marked u) u.wide u.played,g.scene u,g.clear B,g.recorded u h⟩

end Preview
end NR15.Port
