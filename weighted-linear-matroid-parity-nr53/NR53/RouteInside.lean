import NR53.ReachSilent

/-! The one-axis part of a forest never mixes its different top components. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

section

theorem Confined.vanish (c : Confined A₀ L)
    (z : ∀ i ∈ L, ∀ j ∈ L, A.val (Skew.axis F i) (Skew.axis F j) = 0)
    (u : i ∈ L) (d : j ∈ L) :
    A.val (mat A₀ (Skew.axis F i)) (mat A₀ (Skew.axis F j)) = 0 := by
  let x := mat A₀ (Skew.axis F i)
  let y := mat A₀ (Skew.axis F j)
  have e (v : I → F) : v = ∑ a, v a • Skew.axis F a := by
    ext a
    exact (embed_at (f:=id) Function.injective_id v a).symm
  change A.val x y = 0
  rw [e x,map_sum,LinearMap.sum_apply,e y]
  apply sum_eq_zero
  intro a _
  by_cases m : a ∈ L
  · rw [map_smul,LinearMap.smul_apply,map_sum]
    suffices ∑ b, A.val (Skew.axis F a) (y b • Skew.axis F b) = 0 by rw [this,smul_zero]
    apply sum_eq_zero
    intro b _
    rw [map_smul]
    by_cases n : b ∈ L
    · rw [z a m b n,smul_zero]
    · rw [show y b = 0 from c.interior d n,zero_smul]
  · rw [show x a = 0 from c.interior u m,zero_smul,map_zero,LinearMap.zero_apply]

omit [Fintype I] in
theorem Confined.rest (c : Confined A₀ L) (d : Disjoint L J) (v : Confined C₀ J)
    (u : i ∈ L) :
    mat (A₀.trans C₀) (Skew.axis F i) = mat A₀ (Skew.axis F i) := by
  have m := (c.simple u).more (show L ⊆ Jᶜ from fun _ h => Set.disjoint_left.mp d h)
  change (vac (C₀ (A₀ 1)))⁻¹ • firstVec (C₀ (A₀ (basisElt F i))) = _
  rw [v.fixed m,c.one,v.one]
  change _ = (vac (A₀ 1))⁻¹ • firstVec (A₀ (basisElt F i))
  rw [c.one]

theorem Built.no_inner (c : Built r α π p s P₀ A₀)
    (z : ∀ i k, α.together i k → A.val (Skew.axis F i) (Skew.axis F k) = 0)
    (i k : I) (m : α.together i k) :
    A.val (mat A₀ (Skew.axis F i)) (mat A₀ (Skew.axis F k)) = 0 := by
  induction c with
  | void => exact False.elim m
  | pair =>
    exact (confined_id _ _).vanish (fun i v j u => z i j ⟨v,u⟩)
      (Structure.member m).1 (Structure.member m).2
  | merge g h d a b =>
    rcases (show _ ∨ _ from m) with x|x
    · rw [g.confined.rest d h.confined (Structure.member x).1,
        g.confined.rest d h.confined (Structure.member x).2]
      exact a (fun _ _ t => z _ _ (.inl t)) x
    · rw [unit_mat g.operator g.confined.one,LinearMap.comp_apply,LinearMap.comp_apply,
        g.confined.axis (Set.disjoint_left.mp d.symm (Structure.member x).1),
        g.confined.axis (Set.disjoint_left.mp d.symm (Structure.member x).2)]
      exact b (fun _ _ t => z _ _ (.inr t)) x
  | raise g _ u _ _ off small _ _ _ =>
    exact (g.confined.thenOp (isolated u off small)).vanish
      (fun i v j u => z i j ⟨v,u⟩) (Structure.member m).1 (Structure.member m).2
  | adjust _ _ _ a => exact a z m

end

/-! A local branch sees the original alternating form inside the branch and zero outside. -/
section

theorem form_pairing (A : Form F V) : form (pairing A) = A := by
  apply form_ext
  intro x y
  rw [form_apply,pairing_apply,pairing_apply,A.one,A.two]
  simp

theorem form_lift (A : Form F V) (j : I) (v : I → F) (h : v j = 1) :
    form (liftAt A j v h) = A := by
  suffices form (liftAt A j v h) = form (pairing A) from this.trans (form_pairing _)
  apply form_ext
  intro x y
  rw [form_apply,form_apply]
  simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,vac_push]

omit [Fintype I] in
theorem Confined.off (u : Confined A₀ L) (t : i ∉ L) (j : I) :
    physical (form A₀) i j = 0 := by
  change (form A₀).val (Skew.axis F i) (Skew.axis F j) = _
  rw [form_apply]
  change vac (A₀ (basisElt F i * basisElt F j)) / _ = _
  rw [u.remote i t,basisElt,map_mul,vac_gen,zero_mul,zero_div]

def FitsInside (α : Structure I) (A₀ : Op) (K : Matrix I I F) :=
  ∀ i j, α.together i j → physical (form A₀) i j = K i j

theorem FitsInside.surface (c : Built r α π p s P₀ A₀)
    (z : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    FitsInside α A₀ (physical (forestForm A A₀)) := by
  intro i k h
  rw [forestForm,unit_form c.operator c.confined.one (by rw [pairing_apply,A.one]),form_pairing]
  change _ = (form A₀).val (axis F i) (axis F k) + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k))
  rw [c.no_inner z i k h,add_zero]
  rfl

theorem FitsInside.down (m : FitsInside (.stretchBy l α) (A₀.trans (liftAt A j v h)) Dₐ)
    (c : Built r α π p s P₀ A₀)
    (z : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    FitsInside α A₀ Dₐ := by
  intro i k e
  rw [← m i k (Structure.member e),unit_form c.operator c.confined.one
    (by simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,pairing_apply,A.one,map_one]),
    form_lift]
  change _ = (form A₀).val (axis F i) (axis F k) + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k))
  rw [c.no_inner z i k e,add_zero]
  rfl

omit [Fintype I] in
theorem Confined.pair (g : Confined A₀ L) (i j : I) (a : i ∈ L) (b : j ∈ L) :
    OnAxes L (A₀ (basisElt F i * basisElt F j)) := by
  apply g.inside (Set.Subset.refl _)
  simpa using ((OnAxes.unit (S:=L) (F:=F)).left b).left a

omit [Fintype I] in
theorem FitsInside.join (m : FitsInside (.merge α β) (A₀.trans C₀) Dₐ)
    (g : Confined A₀ α.zone) (f : Confined C₀ β.zone) (d : Disjoint α.zone β.zone) :
    FitsInside α A₀ Dₐ ∧ FitsInside β C₀ Dₐ := by
  constructor
  · intro i j a
    obtain ⟨v,w⟩ := Structure.member a
    rw [← m i j (.inl a)]
    have e := (g.pair i j v w).more (show α.zone ⊆ β.zoneᶜ from fun _ h => Set.disjoint_left.mp d h)
    change vac (A₀ (basisElt F i * basisElt F j)) / vac (A₀ 1) =
      vac (C₀ (A₀ (basisElt F i * basisElt F j))) / vac (C₀ (A₀ 1))
    rw [f.fixed e,g.one,f.one]
  · intro i j a
    obtain ⟨v,w⟩ := Structure.member a
    rw [← m i j (.inr a)]
    have e := ((confined_id F β.zone).pair i j v w).more
      (show β.zone ⊆ α.zoneᶜ from fun _ h => Set.disjoint_left.mp d.symm h)
    change OnAxes _ (basisElt F i * basisElt F j) at e
    change vac (C₀ (basisElt F i * basisElt F j)) / vac (C₀ 1) =
      vac (C₀ (A₀ (basisElt F i * basisElt F j))) / vac (C₀ (A₀ 1))
    rw [g.fixed e,g.one]

end

end Spin

end NR53.Wedge
