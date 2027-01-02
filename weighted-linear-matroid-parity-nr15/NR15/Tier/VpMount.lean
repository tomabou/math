import NR15.Tier.VoMount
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


structure Recast (κ κ' : Replace.Packet F) (ν : Fin n → Prop) (d₀ : Fin n → ℕ) [NeZero n] :
    Prop where
  size : κ.1 = κ'.1
  domain : ∀ k < κ.1, Old.area n κ k = Old.area n κ' k
  steps : ∀ k < κ.1, Keep κ ν d₀ k → Reel.step n κ k = Reel.step n κ' k

theorem recast (h : Laurel.Preserved n (proxy x κ) (proxy x κ') (Bottom κ ν d₀)) :
    Recast κ κ' ν d₀ := by
  have l : κ.1 = κ'.1 := h.count
  exact ⟨l,fun k u => (h.group k u).symm,
    fun k u g => Pine.equal u (u.trans_eq l) (h.same k ⟨u,g⟩)⟩

namespace Recast
variable (v : Recast κ κ' ν d₀)
include v

theorem levels (i : Fin n) (u : k ≤ κ.1) : Glass.depth κ i.val k = Glass.depth κ' i.val k := by
  induction k with
  | zero => simp [Glass.depth]
  | succ k ih =>
    have t : Glass.has κ i.val k = true ↔ Glass.has κ' i.val k = true :=
      Set.ext_iff.mp (v.domain k u) i
    rw [Glass.depth_succ,Glass.depth_succ,ih (by omega),if_congr t rfl rfl]

theorem keeping (u : k < κ.1) : Keep κ ν d₀ k ↔ Keep κ' ν d₀ k := by
  unfold Keep Protected
  rw [v.domain k u]
  simp only [mountSlot,v.levels _ u.le]

theorem same (u : k ≤ κ.1) :
    chain (Reel.step n κ) (Keep κ ν d₀) k = chain (Reel.step n κ') (Keep κ' ν d₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Filtered.chain,Filtered.chain,ih (by omega),← v.keeping u]
    by_cases c : Keep κ ν d₀ k
    · rw [ite_eq_left c,ite_eq_left c,v.steps k u c]
    rw [ite_eq_right c,ite_eq_right c]

theorem band (c : SameBand κ d₀) : SameBand κ' d₀ := by
  constructor
  intro k u i x j y
  rw [← v.size] at u
  rw [← v.domain k u] at x y
  unfold mountSlot
  rw [← v.levels _ u.le,← v.levels _ u.le]
  exact c.common _ u i x j y

theorem cover {M : ℕ} (c : SameBand κ d₀) (m : Refit.Cover κ d₀ ν M)
    (p : ∀ k < κ'.1, Old.pin n κ' k ∈ Old.area n κ' k) : Refit.Cover κ' d₀ ν M := by
  apply (v.band c).cover p
  intro i
  rw [← v.size,← v.levels _ le_rfl]
  exact m.shallow i

end Recast

end Prefixes
end NR53.Repair.Actual.Middle.Veil
