import NR53.WideLabVacuum
import NR53.RootSets
import NR53.SwapJoint
import NR53.SwapWords

/-! D.3. An exact root test commutes with the simultaneous replacement, including a fixed set of singleton axes outside the forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {K : Form F (I → F)} {Z : Finset I}
variable {h₀ z : Ext F (I → F)}
namespace Replacement
variable (c : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)

section

include c

theorem returns (m : P w d z y) :
    Exposure p s w d (rewind B X z) (rewind E X y) := by
  have h := unturned ((c.step.based c.away).law (c.build.good.sound.bound m).1) c.step.nodup
  rw [c.step.cost,c.step.side,add_zero,add_zero] at h
  exact h

theorem response (leg : Legal p s A) (m : P w d z y) :
    testAxes (exactForm p A) Z (rewind E X y) ≠ 0 ↔
      w = -(∑ i ∈ Z, p i) ∧ vac (A.C (fixedAxes F Z * rewind B X z)) ≠ 0 := by
  have h := (((fixed_grade p s Z).product (c.returns m)).contract leg.zero_slack).scalar.2
  change vac ((exactForm p A).C (fixedAxes F Z * rewind E X y)) ≠ 0 ↔ _
  unfold exactForm
  rw [h]
  by_cases e : w = -(∑ i ∈ Z, p i)
  · rw [ite_eq_left (by omega),and_iff_right e]
  · rw [ite_eq_right (by omega)]
    simp [e]

end

/-! Use the image of the whole span. No individual preimage of a prescribed virtual monomial is required. -/
section

include c

theorem space (leg : Legal p s A) :
    (∃ y ∈ tightSet Q, testAxes (exactForm p A) Z y ≠ 0) ↔
      ∃ z, Raw P (-(∑ i ∈ Z, p i)) z ∧ vac (A.C (fixedAxes F Z * rewind B X z)) ≠ 0 := by
  have eq : Submodule.span F (tightSet Q) =
      Submodule.span F ((rewind E X).toLinearMap '' tightSet P) := by
    rw [← Submodule.map_span]
    exact c.onto.symm
  rw [span_detect eq]
  constructor
  · rintro ⟨_,⟨y,⟨w,d,z,g⟩,rfl⟩,a⟩
    obtain ⟨h,u⟩ := (c.response leg g).mp a
    subst w
    exact ⟨z,⟨d,y,g⟩,u⟩
  · rintro ⟨z,⟨d,y,g⟩,a⟩
    exact ⟨_,⟨y,⟨_,_,_,g⟩,rfl⟩,(c.response leg g).mpr ⟨rfl,a⟩⟩

end

/-! Detect the exact physical price by a principal test in the restored alternating form. -/
section

include c

theorem support (leg : Legal p s A) (u : Restored α Ω π σ p γ ξ A A₀ Z₀ q K)
    (sep : ∀ i ∈ Z, i ∉ α.zone) :
    (∃ y ∈ tightSet Q, testAxes (exactForm p A) Z y ≠ 0) ↔
      ∃ Y, Pick α Y ∧ weight (twist Z₀ π) Y = -(∑ i ∈ Z, p i) ∧
        vac (K.C (fixedAxes F Z * term F Y.reverse)) ≠ 0 := by
  have off : OnAxes α.zoneᶜ (fixedAxes F Z) :=
    term_in (fun i hi => sep i (mem_toList.mp hi))
  have e (Y : List I) :
      vac (A.C (fixedAxes F Z * rewind B X (A₁ (term F Y.reverse)))) ≠ 0 ↔
        vac (K.C (fixedAxes F Z * term F Y.reverse)) ≠ 0 := by
    rw [← c.step.rewind_remote.product off,← c.link.fresh.remote.product off,
      ← c.link.equation,u.equation]
    simp [u.nonzero]
  rw [c.space leg]
  constructor
  · rintro ⟨z,⟨d,y,g⟩,a⟩
    obtain ⟨Y,m,h,_,rfl⟩ := (c.build.reads _ d z).mp ⟨y,g⟩
    exact ⟨Y,m,h,(e Y).mp a⟩
  · rintro ⟨Y,m,h,a⟩
    exact ⟨_,⟨_,(c.build.reads _ _ _).mpr ⟨Y,m,h,rfl,rfl⟩⟩,(e Y).mpr a⟩

end

end Replacement

end NR53.Wedge.Spin.Deferred
