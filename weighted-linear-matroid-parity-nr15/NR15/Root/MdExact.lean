import NR15.Root.MdFinish
import NR53.DunlinRestorePick

/-! Selective restoration of an upper dictionary containing deeper deferred leaves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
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
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

variable {K : Form F (I → F)} {Z : Finset I}
variable {h₀ z : Ext F (I → F)}
namespace Replacement
variable (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)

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

theorem support (leg : Legal p s A) (u : Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K)
    (sep : ∀ i ∈ Z, i ∉ α.zone) :
    (∃ y ∈ tightSet Q, testAxes (exactForm p A) Z y ≠ 0) ↔
      ∃ Y, Upper.Select ρ' α Y ∧ weight (twist Z₀ π) Y = -(∑ i ∈ Z, p i) ∧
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

/-- The test on arbitrary singleton inputs survives partial restoration. -/
def Possible (Q : FamilyOut F I) (p : I → ℤ) (A : Form F (I → F)) (Z : Finset I) :=
  ∃ y ∈ tightSet Q, testAxes (exactForm p A) Z y ≠ 0

theorem test_relabel
    (e : Upper.Reads α ρ π s P A₀) (v : ValidAt α.zone P p s)
    (leg : Legal p s A) (off : Confined A₀ α.zone)
    (raw : ∀ z, vac (K.C z) = vac (A.C (A₀ z)))
    (eq : generatedBy Q = generatedBy P) (sep : ∀ i ∈ Z, i ∉ α.zone) :
    Possible Q p A Z ↔
      ∃ Y, Upper.Select ρ α Y ∧ weight π Y = -(∑ i ∈ Z, p i) ∧
        vac (K.C (fixedAxes F Z * term F Y.reverse)) ≠ 0 := by
  have outside : OnAxes α.zoneᶜ (fixedAxes F Z) :=
    term_in (fun i hi => sep i (mem_toList.mp hi))
  have localTest {w d : ℤ} {x y : D} (m : P w d x y) :
      testAxes (exactForm p A) Z y ≠ 0 ↔
        w = -(∑ i ∈ Z, p i) ∧ vac (A.C (fixedAxes F Z * x)) ≠ 0 := by
    have h := (((fixed_grade p s Z).product (v.sound.bound m).1).contract leg.zero_slack).scalar.2
    change vac ((exactForm p A).C (fixedAxes F Z * y)) ≠ 0 ↔ _
    unfold exactForm
    rw [h]
    by_cases r : w = -(∑ i ∈ Z, p i)
    · rw [ite_eq_left (by omega),and_iff_right r]
    · rw [ite_eq_right (by omega)]
      simp [r]
  have r := span_detect (F:=F) (A:=tightSet Q) (Y:=tightSet P) eq (testAxes (exactForm p A) Z)
  unfold Possible
  rw [r]
  constructor
  · rintro ⟨y,⟨w,d,x,m⟩,u⟩
    obtain ⟨Y,q,h,_,rfl⟩ := (e w d x).mp ⟨y,m⟩
    obtain ⟨h',f⟩ := (localTest m).mp u
    refine ⟨Y,q,h.trans h',?_⟩
    rwa [raw,off.remote.product outside]
  rintro ⟨Y,q,h,u⟩
  rw [raw,off.remote.product outside] at u
  obtain ⟨y,m⟩ := (e _ _ _).mpr ⟨Y,q,h,rfl,rfl⟩
  exact ⟨_,⟨_,_,_,m⟩,(localTest m).mpr ⟨rfl,u⟩⟩

theorem possible_open
    (b : Upper.Build r α ρ π p s P A₀) (leg : Legal p s A) (sep : ∀ i ∈ Z, i ∉ α.zone) :
    Possible P p A Z ↔
      ∃ Y, Upper.Select ρ α Y ∧ weight π Y = -(∑ i ∈ Z, p i) ∧
        vac ((forestForm A A₀).C (fixedAxes F Z * term F Y.reverse)) ≠ 0 :=
  test_relabel b.reads b.good leg b.confined
    (fun z => (forestForm_vac A b.operator b.confined.one z).symm) rfl sep

theorem Replacement.equal_test
    (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (m : Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p s A) :
    ∃ Q' C M H, Upper.Display true α ρ' (twist Z₀ π) q (twist Z₀ σ) Q' C M ∧
      Upper.Residue α (twist Z₀ π) (twist Z₀ σ) H ∧ K = H.plus (forestForm M C) ∧
      ∀ Z : Finset I, (∀ i ∈ Z, i ∉ α.zone) → (Possible Q p A Z ↔ Possible Q' q M Z) := by
  let L := form (rootStage A B X [])
  have u : vac (A.C x) ≠ 0 := by
    have d := m.nonzero
    rwa [c.link.equation,c.link.fresh.one,c.step.unit] at d
  have raw (z : D) : vac (K.C z) = vac (L.C (A₁ z)) := by
    have e := m.equation z
    rw [show A₀ ((toggle F Z₀).symm 1) = x from by
      rw [c.link.equation,c.link.fresh.one,c.step.unit],c.value u z] at e
    exact (mul_right_cancel₀ u e).symm
  have eq := c.colors base
  have v := a.turn c.pairs
  have t₀ := odd_twist Z₀ o
  rw [eq] at v t₀ ⊢
  have legal : Legal q t L := (c.root_filter leg).input
  obtain ⟨Q₀,Q',C,H,r,f⟩ := c.build.present t₀ v (inner_legal _ legal)
  let M := outerBlock α.full L
  have e (x) : M.C (C (H.C x)) = L.C (A₁ x) := by
    rw [← Upper.baked_apply,f]
    unfold M
    rw [← Form.combine,partition_block]
  refine ⟨Q',C,M,H,⟨r.tree,outer_legal _ legal,out_zero _ _⟩,r.residue,?_,?_⟩
  · apply Contacts.vac_unique
    intro z
    rw [raw,Form.combine,← forestForm_vac _ r.tree.build.operator r.tree.build.confined.one,e]
  intro Z sep
  have f₀ := test_relabel (K:=K) (A:=M) r.reads r.sound (outer_legal _ legal) r.confined
    (fun z => (raw z).trans (congrArg vac (e z).symm)) r.span.symm sep
  have eq : ∑ i ∈ Z, q i = ∑ i ∈ Z, p i := sum_congr rfl fun i h => m.fixed i (sep i h)
  rw [f₀,eq]
  exact c.support leg m sep

end NR53.Wedge.Spin.Deferred.Nested
