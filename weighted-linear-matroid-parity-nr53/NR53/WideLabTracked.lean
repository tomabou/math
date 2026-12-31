import NR53.WideLabUpperFace
import NR53.WideLabVacuum

/-! D.3. A printed expression and the registered one have the same equality component at a surviving choice. The price alone suffices for the raw relation. -/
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

theorem erase_side (e : Exposure p s w d x y) : Exposure p 0 w 0 x y := by
  induction e with
  | nil => exact .nil
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale r _ a => exact a.scale r
  | up _ m a => exact a.up m
  | left i _ a => exact (a.left i).change rfl (by simp)

theorem agree_star {z : D} {d' : ℤ}
    (e : Exposure p s w d x y) (c : Exposure p s w d' x z)
    (m : y ∈ Submodule.span F (stars F a L)) (t : z ∈ Submodule.span F (stars F a L))
    (n : y ≠ 0) : y = z ∧ d = d' := by
  have u := (erase_side e).focus_unique (erase_side c) a
  rw [focus_span a L m,focus_span a L t] at u
  subst z
  refine ⟨rfl,?_⟩
  by_contra h
  exact n ((grade_exact e m).symm.trans (grade_other c (by simp [Ne.symm h])))

theorem parallel_tight (a₀ : Parallel Q P)
    (r : Realizes p s P (stars F a L)) (r' : Realizes p s Q (stars F a L))
    (t : P w d x y) (e : y ≠ 0) : Q w d x y := by
  obtain ⟨b,z,h⟩ := (a₀ w x).mpr ⟨d,y,t⟩
  have m : y ∈ Submodule.span F (stars F a L) := by
    rw [← r.span]
    exact Submodule.subset_span ⟨_,_,_,t⟩
  have n : z ∈ Submodule.span F (stars F a L) := by
    rw [← r'.span]
    exact Submodule.subset_span ⟨_,_,_,h⟩
  obtain ⟨rfl,rfl⟩ := agree_star (r.bound t).1 (r'.bound h).1 m n e
  exact h

/-! D.3. A surviving trial records its exact bottom support. The reversal supplied by the structural induction is forced to use that same set of axes. -/
section
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}

structure Origin (L Δ : Set I) (A₀ : Op) (x : D) (X : List I) : Prop where
  nodup : X.Nodup
  inside : ∀ i ∈ X, i ∈ L
  labels : ∀ i, i ∈ X ↔ i ∈ Δ
  central : ∀ z, z * term F X.reverse = term F X.reverse * z
  equation : x = A₀ (term F X.reverse)

structure Tracked (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (Δ : Set I) (x y : D) : Prop where
  sample : trials α Ω π σ p s γ ξ Q A₀ 0 0 x y
  source : y ≠ 0 → ∃ X, Origin α.zone Δ A₀ x X

theorem Tracked.recover (t : Tracked α Ω π σ p s γ ξ Q A₀ Δ x y) (n : y ≠ 0) :
    Recover α Ω π σ p s γ ξ Q A₀ x := t.sample.2.2.2.2.2 n

theorem Replacement.identifies (c : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (m : Origin α.zone Δ A₀ x Y) :
    ∀ i, i ∈ Z₀ ↔ i ∈ Δ := by
  have e : A₀ ((toggle F Z₀).symm 1) = x := by
    rw [c.link.equation,c.link.fresh.one,c.step.unit]
  rw [inverse,from_empty (List.nodup_reverse.mpr c.link.nodup),m.equation] at e
  have d := term_order (F:=F) c.link.nodup m.nodup (A₀.injective e)
  exact fun i => d.mem_iff.trans (m.labels i)

end

end NR53.Wedge.Spin.Deferred
