import NR15.Tier.WgMount
import NR15.Flag.GlassBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {K₁ : Form F (Fin n → F)}
    {Q : FamilyOut F (Fin n)}


theorem paid_leaves
    (a : Under m τ φ X H₀ (Branched.rowBits n d))
    (p₀ : Payments τ.root (leafPrice n z) τ.base) :
    Approved m τ.root φ (leafPrice n z) (signs (Branched.rowBits n d)) X := by
  have t := a.approved.shifted p₀
  refine ⟨t.pair,?_⟩
  intro j l α s v c y
  obtain ⟨⟨u,g,w⟩,h,e⟩ := t.cut j (l+(leafPrice n z j - τ.base j)) α s ⟨l,v,rfl⟩ c y
  exact ⟨⟨u,g,w⟩,h,e⟩

def rawFees (n : ℕ) (z : Cabinet F) := padAxes (leafPrice n z) 0

abbrev sheetsAt (n d : ℕ) (z : Cabinet F) := applyIdle n d (logbook z) (rawFees n z)

abbrev storedGuide (n d : ℕ) (z : Cabinet F) := shortOutput (sheetsAt n d z)

def nothing (F : Type) [Field F] (n : ℕ) : Form F (Fin n → F) := ⟨0,fun _ => rfl⟩

set_option maxHeartbeats 1100000 in
theorem Image.prep (u : Image m τ.root X d z J K γ P A₀)
    (a : Under m τ φ X H₀ (Branched.rowBits n d)) (p₀ : Payments τ.root (leafPrice n z) τ.base)
    (s : Observed.Source n d z) (b : Wide n (logbook z)) (c : Cedar.Distinct n (logbook z))
    (g : Graded J (Branched.rowBits n d) Bool.not) :
    Verified n d (logbook z) (rawFees n z) (Uncut.thin z).2 (Roll.depth (Roll.layer z)) ∧
      ∃ q Q A₁ K₁, Release.Renewed τ.root (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.rowBits n d)
        γ A₀ (nothing F n) (logbook z) (storedGuide n d z).1 q Q A₁ K₁ := by
  have t := u.detail.kept
  rw [color_of u.width] at t
  have r := (paid_leaves a p₀).of_matches u.detail.leaves u.detail.zone.subset
  have fees (i : Fin n) : rawFees n z i.val = leafPrice n z i := pad_axis _ _ i
  obtain ⟨Y,w⟩ := u.frame g
  let names := padAxes (fun i => (τ.root i).val) 0
  let virtual := padAxes (fun i => decide (i ∈ γ.hidden)) false
  have h : Wave.Ready (test n d Y (logbook z) (rawFees n z) names virtual)
      false γ τ.root τ.root (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.rowBits n d)
        P A₀ (nothing F n) ∅ [] := by
    refine ⟨t,u.detail.count,r.uniform,fun i j g => (g rfl).elim,fun _ _ _ => rfl,w,
      fees,fun i => pad_axis (fun j => (τ.root j).val) 0 i,?_,?_,?_,List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h),
      Set.empty_subset _,τ.fixed,r.labels,r.fees,r.lasts⟩
    · intro i
      change virtual i.val = true ↔ _
      rw [show virtual i.val = decide (i ∈ γ.hidden) from pad_axis (fun j => decide (j ∈ γ.hidden)) false i,decide_eq_true_eq]
    · intro i
      exact iff_of_false (by change ¬false = true;decide) id
    · intro i
      exact iff_of_false (by change ¬false = true;decide) List.not_mem_nil
  have e : Refill.Partners γ.zone := u.detail.zone.symm ▸ a.partners
  exact ⟨Release.verify h e s (u.silent s b c) s.padding,
    update_empty t u.detail.count fees r.uniform h.direct h.openAt b⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
