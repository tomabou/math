import NR15.Port.Proofs
import NR15.Port.Entries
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


theorem openInput : Pages.OpenInput y.1.2.1 (renew n κ y.2) [] :=
  survey g.wave g.friends g.pad g.compact

theorem shadow : Shadow (leafBits n y) κ (σ₁) (μ₁) := by
  let _ : NeZero (renew n κ y.2).width := ‹NeZero n›
  obtain ⟨π,K,h,_⟩ := g.openInput.licensed
  refine survey_shadow h rfl rfl ?_
  intro o b i a
  have h₀ := g.first.tape.taped.span
  rw [zero_add,← g.first.length,g.first.zone] at h₀
  have w : i ∈ realm e := h₀.inside o (Nat.zero_le _) b _ a
  rw [sign_eq (real_active e w)]
  exact (ite_eq_right (show ¬ i ∈ {j : Fin n | j ∈ ([]:List (Fin n))} from List.not_mem_nil)).symm

theorem sorted (k : Canopy.Sorted n κ) : Canopy.Sorted n (μ₁) :=
  k.same g.shadow.1 (fun o b => (g.shadow.2 o b).area)

theorem local_rows : Needles.Nearby (σ₁) (μ₁) (D₁).1 ∧ Needles.Windowed (σ₁) (μ₁) (D₁).1 := by
  let _ : NeZero (renew n κ y.2).width := ‹NeZero n›
  have f : Shadow (Bands.colors n y.1.2.1) (renew n κ y.2).1 (σ₁) (μ₁) :=
    ⟨g.shadow.1,fun k h => ⟨(g.shadow.2 k h).area,(g.shadow.2 k h).grade⟩⟩
  exact ⟨Lobby.sparse_rows g.openInput f,Lobby.in_window g.openInput f⟩

theorem sound : Forest.Splice.Sound n (shortOutput (idle n y κ)) :=
  ⟨rfl,survey_blocks g.openInput,survey_correct_spots g.openInput⟩

theorem replay (h : Played (orderTag n (μ₁)) (raw α).zone (leafFees n y)) :
    Played (orderTag n (μ₁)) (raw α).zone (π₁) := by
  obtain ⟨D,f,u,a,b⟩ := h
  refine ⟨D,f,u,fun i v => (a i v).trans ?_,b⟩
  rw [raw_zone,g.first.zone] at v
  exact (ite_eq_right (show ¬dummyRow e i from real_active e v)).symm

theorem stored (k : Shelf.Ok (u₁) (raw α) (Own e) id (π₁) π (σ₁) Q A₁ B)
    (w₀ : Wide n (μ₁)) (h : Played (orderTag n (μ₁)) (raw α).zone (leafFees n y)) :
    Pivot.Stored n (raw α) (π₁) (σ₁) (μ₁) (D₁).1 (D₁).2 (u₁).board.2.1 := by
  have u := g.replay h
  exact ⟨g.first.strong g.wide,g.friends,rated k.tape k.length u,
    compression k g.friends (of_played u) w₀ (raw_ripe _),padded_next g.pad,
    g.shadow.short g.short,Root.Needles.prepared k.tape (raw_ripe _) k.length g.sound,
    g.local_rows.1,g.local_rows.2⟩

end Preview
end NR15.Port
