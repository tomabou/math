import NR15.Tier.VrMount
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


theorem commute_inverse (h : Commute G J) (u : IsUnit J) : Commute G J⁻¹ := by
  have g := (Matrix.isUnit_iff_isUnit_det _).mp u
  change G * J⁻¹ = J⁻¹ * G
  calc
    G * J⁻¹ = (J⁻¹ * J) * G * J⁻¹ := by rw [Matrix.nonsing_inv_mul _ g,one_mul]
    _ = J⁻¹ * G := by
      rw [mul_assoc J⁻¹ J G,← h.eq,mul_assoc,mul_assoc,Matrix.mul_nonsing_inv _ g,mul_one]

theorem cancel_transport (u : IsUnit J) (K : Matrix (Fin n) (Fin n) F) :
    Repair.transport J (Repair.transport J⁻¹ K) = K := by
  rw [transport_comp,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u),transport_one]

theorem uncurl (b : Match.Straight n χ κ) (s : SameBand κ d₀)
    (K : Matrix (Fin n) (Fin n) F) :
    Slice.through κ (fun _ => True) K κ.1 =
      Repair.transport (chain (Reel.step n κ) (Reel.flagged κ ν) κ.1)⁻¹
      (Repair.transport (chain (Reel.step n κ) (Refit.Near κ d₀ ν) κ.1)⁻¹
      (Repair.transport (chain (Reel.step n κ) (Keep κ ν d₀) κ.1)⁻¹ K)) := by
  rw [Slice.through,factored (ν:=ν) b s,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    ← transport_comp,← transport_comp]

theorem assembled {χ₂ : Fin n → Bool} {M : ℕ}
    (a : Match.Straight n χ κ) (b : Match.Straight n χ₂ κ')
    (x : SameBand κ d₀) (y : SameBand κ' d₀)
    (u : Refit.Cover κ d₀ ν M) (v : Refit.Cover κ' d₀ ν M)
    (f : chain (Reel.step n κ) (Keep κ ν d₀) κ.1 = chain (Reel.step n κ') (Keep κ' ν d₀) κ'.1)
    (g : Commute G (chain (Reel.step n κ) (Keep κ ν d₀) κ.1)) :
    Transfer κ κ' ν d₀ M G := by
  refine ⟨u,v,fun K => ?_⟩
  have units (p : ℕ → Prop) : IsUnit (chain (Reel.step n κ) p κ.1) :=
    Filtered.unit (fun k t _ => a.ordered.unit _ t)
  have r := commute_inverse g (units _)
  rw [uncurl (ν:=ν) b y,uncurl (ν:=ν) a x,← f,cancel_transport (units _),
    cancel_transport (units _)]
  congr 1
  congr 1
  rw [transport_comp,transport_comp,r.eq]

theorem complete {χ₂ : Fin n → Bool} {M : ℕ}
    (a : Charted n κ χ z) (b : Match.Straight n χ₁ η) (c : Match.Straight n χ₂ κ')
    (u : Refit.Cover κ (limit z T) ν M) (v : Refit.Cover η (limit z T) ν M)
    (w : Held n κ η (limit z T)) (r : Recast η κ' ν (limit z T))
    (g : ∀ i : Fin n, 0 < limit z T i → Rests G i) :
    Transfer κ κ' ν (limit z T) M G := by
  have d := SameBand.fresh a w
  have f := r.same le_rfl
  rw [r.size] at f
  exact assembled a.tape c (SameBand.old a) (r.band d) u (r.cover d v c.pivot)
    ((same_product a b w).trans (by rw [r.size];exact f)) (end_comm a g)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
