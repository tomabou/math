import NR15.Tier.VqMount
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

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}


theorem quiet_iff : (¬ Reel.flagged κ ν k) ↔ Pine.Calm ν (Old.area n κ k) :=
  ⟨fun n i e h => n ⟨i,e,h⟩,fun c ⟨i,e,h⟩ => c i e h⟩

theorem near_iff (a : Match.Straight n χ κ) (b : SameBand κ d₀) (u : k < κ.1) :
    Refit.Near κ d₀ ν k ↔ ¬ Reel.flagged κ ν k ∧ ¬ Keep κ ν d₀ k := by
  constructor
  · rintro ⟨w,p⟩
    refine ⟨w,?_⟩
    rintro ⟨_,i,x,h⟩
    have g := b.common k u i x _ (a.pivot _ u) h
    unfold mountSlot at g
    omega
  rintro ⟨c,y⟩
  refine ⟨c,le_of_not_gt fun g => y ⟨quiet_iff.mp c,_,a.pivot _ u,g⟩⟩

theorem unrated_split (a : Match.Straight n χ κ) (b : SameBand κ d₀)
    (u : k ≤ κ.1) :
    chain (Reel.step n κ) (fun l => ¬ Reel.flagged κ ν l) k =
      chain (Reel.step n κ) (Keep κ ν d₀) k * chain (Reel.step n κ) (Refit.Near κ d₀ ν) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have r := near_iff (ν:=ν) a b (show k < κ.1 from u)
    by_cases h : Keep κ ν d₀ k
    · have v := quiet_iff.mpr h.1
      have s := mt r.mp (fun w => w.2 h)
      have g : Commute (Reel.step n κ k) (chain (Reel.step n κ) (Refit.Near κ d₀ ν) k) := by
        apply Filtered.commute
        intro l d y
        have f := ((near_iff a b (d.trans u)).mp y).2
        apply (a.ordered.localAt k u).comm (a.ordered.localAt l (d.trans u))
        exact Set.disjoint_left.mpr (fun i x m => f (h.earlier b a.ordered u d x m))
      rw [Filtered.taken (A:=fun l => ¬ Reel.flagged κ ν l) v,Filtered.taken h,
        Filtered.skipped s,ih (by omega),mul_assoc,mul_assoc,g.eq]
    rw [Filtered.skipped h]
    by_cases v : ¬ Reel.flagged κ ν k
    · rw [Filtered.taken (A:=fun l => ¬ Reel.flagged κ ν l) v,
        Filtered.taken (r.mpr ⟨v,h⟩),ih (by omega),mul_assoc]
    rw [Filtered.skipped (A:=fun l => ¬ Reel.flagged κ ν l) v,
      Filtered.skipped (mt r.mp (fun w => v w.1)),ih (by omega)]

theorem factored (a : Match.Straight n χ κ) (b : SameBand κ d₀) :
    chain (Reel.step n κ) (fun _ => True) κ.1 =
      chain (Reel.step n κ) (Keep κ ν d₀) κ.1 *
      chain (Reel.step n κ) (Refit.Near κ d₀ ν) κ.1 *
      chain (Reel.step n κ) (Reel.flagged κ ν) κ.1 := by
  rw [← unrated_split a b le_rfl]
  simpa only [Reel.full,Reel.uncharged,Reel.marked,zero_add] using a.ordered.factor ν

end Prefixes
end NR53.Repair.Actual.Middle.Veil
