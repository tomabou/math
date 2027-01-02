import NR53.SwapPrice
import NR53.Private

/-! O.3 length one. In between two updates only the dual coordinate
maps of the live unit columns are needed. They are unique. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}

section

abbrev Coefs (F : Type) [Field F] (r : ℕ) :=
  Fin r → (Fin r → F) →ₗ[F] F

def unit (F : Type) [Field F] (i : Fin r) := Pi.basisFun F (Fin r) i

structure Live (A : Mat F r p) (J : Selection p) (S : Selection r) (E : Coefs F r) : Prop where
  completed : Completed A J S
  zero : ∀ l ∈ S, ∀ i ∈ J, ∀ b, E l (A.col (i,b)) = 0
  one : ∀ l ∈ S, ∀ j ∈ S, E l (unit F j) = if l = j then 1 else 0

variable {E D : Coefs F r}

theorem Live.unique (h : Live A J S E) (k : Live A J S D) (l : Fin r) (m : l ∈ S) :
    E l = D l := by
  apply LinearMap.ext
  intro v
  have t : v ∈ Submodule.span F (Set.range (augmented A J S)) := by
    rw [h.completed.spans];trivial
  induction t using Submodule.span_induction with
  | mem y u =>
    obtain ⟨(⟨i,b⟩|i),rfl⟩ := u
    · exact (h.zero l m _ i.property b).trans (k.zero l m _ i.property b).symm
    · exact (h.one l m _ i.property).trans (k.one l m _ i.property).symm
  | zero => rw [map_zero,map_zero]
  | add x y _ _ q z => rw [map_add,map_add,q,z]
  | smul a x _ z => rw [map_smul,map_smul,z]

def fresh (A : Mat F r p) (e : LocalAxes J S ≃ Fin r) : Coefs F r := fun l =>
  if t : l ∈ S then
    (LinearMap.proj (e (.inr ⟨l,t⟩))).comp ((base A e)⁻¹).mulVecLin
  else 0

theorem fresh_at (h : Completed A J S) (e : LocalAxes J S ≃ Fin r)
    (l : Fin r) (t : l ∈ S) (j : LocalAxes J S) :
    fresh A e l (augmented A J S j) = if Sum.inr (⟨l,t⟩ : ↥S) = j then 1 else 0 := by
  have y : augmented A J S j = (base A e).col (e j) := by
    funext a
    change _ = ground A (old e (e j)) a
    rw [old,Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> rfl
  rw [y,fresh,dite_eq_left t]
  change ((base A e)⁻¹ * (base A e)) (e (.inr ⟨l,t⟩)) (e j) = _
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (base_unit h _)),one_apply]
  simp

theorem initial (h : Completed A J S) (e : LocalAxes J S ≃ Fin r) : Live A J S (fresh A e) := by
  refine ⟨h,?_,?_⟩
  · intro l t i m b
    exact (fresh_at h e l t (.inl (⟨i,m⟩,b))).trans (by simp)
  · intro l t i m
    exact (fresh_at h e l t (.inr ⟨i,m⟩)).trans (by simp)

theorem Live.entry (h : Live A J S E) (e : LocalAxes J S ≃ Fin r)
    (l : Fin r) (t : l ∈ S) (i : Fin p) (b : Bool) :
    E l (A.col (i,b)) = chart A e (e (.inr ⟨l,t⟩)) (i,b) := by
  rw [h.unique (initial h.completed e) l t,fresh,dite_eq_left t]
  rfl

end

/-! The two columns can be inserted exactly when the two residual
vectors are independent on the unit rows being removed. -/
section
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}

def Independent (E : Coefs F r) (A : Mat F r p) (i : Fin p) (U : Selection r) :=
  ∀ a b : F, (∀ l ∈ U, a*E l (A.col (i,false)) + b*E l (A.col (i,true)) = 0) →
    a = 0 ∧ b = 0

theorem two_iff {I : Type} (f : Bool → I → F) :
    LinearIndependent F f ↔
    ∀ a b : F, (∀ l : I, a*f false l+b*f true l = 0) → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b z
    let g := fun c : Bool => if c then b else a
    have w := h g (by
      funext l
      rw [Finset.sum_apply,Fintype.sum_bool,add_comm]
      exact z l)
    exact ⟨w false,w true⟩
  · intro h c z
    have w := h (c false) (c true) (by
      intro l
      have eq := congrFun z l
      rw [Finset.sum_apply,Fintype.sum_bool,add_comm] at eq
      exact eq)
    rintro (_|_) <;> tauto

theorem Live.independent (h : Live A J S E) (m : i ∉ J) (u : T ⊆ S) :
    LinearIndependent F (augmented A (insert i J) T) ↔ Independent E A i (S \ T) := by
  let e : LocalAxes J S ≃ Fin r :=
    Fintype.equivFinOfCardEq ((local_axes_card J S).trans h.completed.2)
  let k : ↥(insert i J \ J) := ⟨i,by simp [m]⟩
  let d := fun b : Bool => (k,b)
  have y : Function.Bijective d := by
    refine ⟨fun _ _ w => congrArg Prod.snd w,?_⟩
    rintro ⟨l,b⟩
    have z := l.property
    simp only [mem_sdiff,mem_insert] at z
    exact ⟨b,Prod.ext (Subtype.ext (by change i = l.val;exact ((z.1).resolve_right z.2).symm)) rfl⟩
  let g := Equiv.ofBijective d y
  rw [← minor_iff h.completed e _ u,← linearIndependent_equiv g,two_iff]
  unfold Independent
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply imp_congr_left
  constructor
  · intro w l z
    have t := (mem_sdiff.mp z).1
    rw [h.entry e l t,h.entry e l t]
    exact w (.inr ⟨l,z⟩)
  · rintro w (⟨j,c⟩|l)
    · have := j.property
      simp only [mem_sdiff,mem_insert] at this;tauto
    · have t := w l.val l.property
      rw [h.entry e l.val (mem_sdiff.mp l.property).1,
          h.entry e l.val (mem_sdiff.mp l.property).1] at t
      exact t

theorem Live.add_iff (h : Live A J S E) (m : i ∉ J) :
    Free A (insert i J) ↔ Independent E A i S := by
  have w := h.independent m (empty_subset S)
  rw [sdiff_empty] at w
  rw [← w,free_iff]
  have a : augmented A (insert i J) ∅ = Sum.elim (selected A (insert i J)).col
      (singleColumn F (∅ : Selection r)) := rfl
  rw [a,augment_independent (u := id) (by simp)]
  rfl

end

end NR53.Ordinary.Greedy
