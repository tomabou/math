import NR15.Tier.VsMount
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

variable {Q P₂ : FamilyOut F (Fin n)} {ζ : Upper (Fin n)}
 {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
 {K₀ K₁ : Form F (Fin n → F)} {names : Mem ℕ} {virtual : Mem Bool} {V : Grid F} {M : ℕ}


theorem site (a : Charted n κ χ z)
    (u : Upper.Kept (orderTag n η).Known false 0 ζ ψ (rawFee n fees) p (signs χ₁) Q A₁)
    (w : ζ.nodes = η.1) (r : Ripe ζ) (s : Canopy.Sorted n η)
    (l : Upper.Kept (orderTag n (Retie.next n η fees)).Known true 0 ζ ψ
      (rawFee n fees) q (signs χ₁) P₂ A₂)
    (b : Restitch.Played (orderTag n (Retie.next n η fees)) ζ.zone (rawFee n fees))
    (v : Held n κ η (limit z T))
    (c : Pine.Condition n (replica n (leafPrice n z) κ) ν)
    (g : ∀ i : Fin n, 0 < limit z T i → rawFee n fees i = leafPrice n z i) :
    Recast η (Retie.next n η fees) ν (limit z T) := by
  let x : Tableau F := ((n,fun _ => false,fun _ _ => 0),fees)
  have e := cared (x:=x) a (Needles.straight u r w.symm).1 v c (legal_kept u r w.symm) s g
  exact recast (preserved_upper (x:=x) u w.symm l b (fun _ _ => rfl) e)

structure ProtectedBase (κ η κ' : Replace.Packet F) (ν : Fin n → Prop) (d₀ : Fin n → ℕ)
    [NeZero n] (M : ℕ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  held : Held n κ η d₀
  recast : Recast η κ' ν d₀
  cover : ∀ μ : Fin n → Prop, Refit.Cover η d₀ μ M
  upper : ∀ μ : Fin n → Prop, Refit.Cover κ' d₀ μ M
  transfer : Transfer κ κ' ν d₀ M G

set_option maxHeartbeats 1200000 in
theorem Pass.retains (v : Pass n T z y)
    (w : ∀ i, TrueDepth (piles n z i)) (t : ∀ i, TrueDepth (piles n y i))
    (a : Charted n κ χ z)
    (r : Wide n κ) (u : Cedar.Distinct n κ)
    (c : Pine.Condition n (replica n (leafPrice n z) κ) ν)
    (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (s : Observed.Source n d y)
    (f : Dispatched n d y ψ ρ V names virtual γ P A₀ K₀ ζ Q A₁ q P₂ A₂ K₁)
    (p : T ≤ M*M) (l : 1 ≤ M) :
    ProtectedBase κ (Observed.stack n y).1 (Release.report n d y).1 ν (limit z T)
      (4*M) (axisChange ρ (Observed.stack n y).2.1) := by
  have b := charted_raw g s t
  have e := f.shaved
  have j := f.renewed
  have q := after_trim a (v.held a b w) u r e.trace
  have o := (Needles.straight e.tape e.ripe e.length).1
  have y₀ := (Needles.straight j.tape e.ripe j.length).1
  have m₀ (i : Fin n) := kept_fees (i:=i) g h a b v w u r
  have d₀ : Recast (Observed.stack n y).1 (Release.report n d y).1 ν (limit z T) :=
    site a e.tape e.length.symm e.ripe ((sorted_raw s).trim e.trace) j.tape j.played q c
      (fun i m => (m₀ i m).2)
  have x (μ : Fin n → Prop) := v.covers (ν:=μ) a b w t e.trace q o.pivot p l
  have f₁ := SameBand.fresh a q
  refine ⟨q,d₀,fun μ => (x μ).2,?_,complete a o y₀ (x ν).1 (x ν).2 q d₀ ?_⟩
  · intro μ
    apply (d₀.band f₁).cover y₀.pivot
    intro i
    rw [← d₀.size,← d₀.levels _ le_rfl]
    exact (x μ).2.shallow i
  exact fun i m => (m₀ i m).1

end Prefixes
end NR53.Repair.Actual.Middle.Veil
