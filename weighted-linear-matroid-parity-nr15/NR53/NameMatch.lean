import NR53.BiForm
import NR53.Uncovered
import NR53.Augment

/-! The unchanged basic columns can be placed after the newly
inserted pairs in the basis test. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}

def keeps (J : Selection p) (S : Selection r) : Ground r p → Prop :=
  Sum.elim (fun i => i.1 ∈ J) (fun i => i ∈ S)

theorem range_ids {g : Ground r p} : g ∈ Set.range (ids J S) ↔ keeps J S g := by
  constructor
  · rintro ⟨(⟨i,b⟩|i),rfl⟩ <;> exact i.property
  · cases g with
    | inl ib => exact fun h => ⟨.inl (⟨ib.1,h⟩,ib.2),rfl⟩
    | inr i => exact fun h => ⟨.inr ⟨i,h⟩,rfl⟩

def lost (J K : Selection p) (S T : Selection r) :
    LocalAxes (J \ K) (S \ T) → LocalAxes J S :=
  Sum.map (fun i => (⟨i.1.val,(mem_sdiff.mp i.1.2).1⟩,i.2))
    (fun i => ⟨i.val,(mem_sdiff.mp i.2).1⟩)

def old (e : LocalAxes J S ≃ Fin r) := ids J S ∘ e.symm

theorem old_inj (e : LocalAxes J S ≃ Fin r) : Function.Injective (old e) :=
  ids_injective.comp e.symm.injective

def survivors (e : LocalAxes J S ≃ Fin r) (K : Selection p) (T : Selection r) : Finset (Fin r) :=
  by classical exact univ.filter (fun j => keeps K T (old e j))

@[simp] theorem survives {i : Fin r} : i ∈ survivors e K T ↔ keeps K T (old e i) := by
  classical simp [survivors]

theorem outside (e : LocalAxes J S ≃ Fin r) (K : Selection p) (T : Selection r)
    (x : Fin r) : x ∉ survivors e K T ↔ ∃ i, (e ∘ lost J K S T) i = x := by
  rw [survives]
  constructor
  · intro h
    obtain ⟨(⟨i,b⟩|i),rfl⟩ := e.surjective x
    · simp only [old,Function.comp_apply,Equiv.symm_apply_apply] at h
      exact ⟨.inl (⟨i.val,mem_sdiff.mpr ⟨i.2,h⟩⟩,b),rfl⟩
    · simp only [old,Function.comp_apply,Equiv.symm_apply_apply] at h
      exact ⟨.inr ⟨i.val,mem_sdiff.mpr ⟨i.2,h⟩⟩,rfl⟩
  · rintro ⟨(⟨i,b⟩|i),rfl⟩ <;>
      simp only [old,Function.comp_apply,Equiv.symm_apply_apply] <;> exact (mem_sdiff.mp i.2).2

def changedIds (e : LocalAxes J S ≃ Fin r) (K : Selection p) (T : Selection r) :
    LocalAxes (K \ J) (survivors e K T) → Ground r p :=
  Sum.elim (fun i => .inl (i.1.val,i.2)) (fun i => old e i.val)

theorem old_mem (e : LocalAxes J S ≃ Fin r) (i : Fin r) :
    keeps J S (old e i) := range_ids.mp ⟨_,rfl⟩

theorem changed_inj (e : LocalAxes J S ≃ Fin r) (K : Selection p) (T : Selection r) :
    Function.Injective (changedIds e K T) := by
  rw [changedIds,Sum.elim_injective]
  refine ⟨?_,(old_inj e).comp Subtype.val_injective,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    simp at h ⊢; exact h
  · intro i j q
    have z := old_mem e j.val
    rw [← q] at z
    exact (mem_sdiff.mp i.1.property).2 z

theorem changed_range (e : LocalAxes J S ≃ Fin r) (K : Selection p) (u : T ⊆ S) :
    Set.range (changedIds e K T) = Set.range (ids K T) := by
  ext g
  rw [range_ids]
  constructor
  · rintro ⟨(i|j),rfl⟩
    · exact (mem_sdiff.mp i.1.2).1
    · exact survives.mp j.2
  · intro h
    by_cases a : keeps J S g
    · obtain ⟨l,rfl⟩ := range_ids.mpr a
      have y : old e (e l) = ids J S l := by simp [old]
      exact ⟨.inr ⟨e l,survives.mpr (by rwa [y])⟩,y⟩
    · rcases g with ⟨i,b⟩|i
      · exact ⟨.inl (⟨i,mem_sdiff.mpr ⟨h,a⟩⟩,b),rfl⟩
      · exact (a (u h)).elim

/-! The chart of an arbitrary completed solution. Its regular
principal exchanges are exactly the other completed solutions. -/
def base (A : Mat F r p) (e : LocalAxes J S ≃ Fin r) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => ground A (old e j) i

def chart (A : Mat F r p) (e : LocalAxes J S ≃ Fin r) := (base A e)⁻¹ * A

theorem base_unit (h : Completed A J S) (e : LocalAxes J S ≃ Fin r) :
    IsUnit (base A e) := by
  rw [← linearIndependent_cols_iff_isUnit]
  have w : LinearIndependent F (ground A ∘ ids J S) := by rw [← ground_ids]; exact h.1
  exact w.comp _ e.symm.injective

theorem transformed (h : Completed A J S) (e : LocalAxes J S ≃ Fin r) (K : Selection p)
    (T : Selection r) :
    ((base A e)⁻¹).mulVecLin ∘ (ground A ∘ changedIds e K T) =
      Sum.elim (selected (chart A e) (K \ J)).col (singleColumn F (survivors e K T)) := by
  funext j
  rcases j with i|i
  · change (base A e)⁻¹ *ᵥ A.col (i.1.val,i.2) = ((base A e)⁻¹ * A).col (i.1.val,i.2)
    rfl
  · change (base A e)⁻¹ *ᵥ (base A e).col i.val = _
    have m := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (base_unit h e))
    have y := congrArg (fun M => Matrix.col M i.val) m
    exact y.trans (by ext j; simp [singleColumn,Pi.single_apply,one_apply])

def minor (A : Mat F r p) (e : LocalAxes J S ≃ Fin r) (K : Selection p) (T : Selection r) :=
  (selected (chart A e) (K \ J)).submatrix (e ∘ lost J K S T) id

theorem minor_iff (h : Completed A J S) (e : LocalAxes J S ≃ Fin r)
    (K : Selection p) (u : T ⊆ S) :
    LinearIndependent F (minor A e K T).col ↔ LinearIndependent F (augmented A K T) := by
  have a : LinearIndependent F (ground A ∘ changedIds e K T) ↔
      LinearIndependent F (augmented A K T) := by
    rw [ground_ids,← linearIndepOn_range_iff (changed_inj _ _ _) _,changed_range _ _ u,
      linearIndepOn_range_iff ids_injective]
  rw [← a]
  let L := ((base A e)⁻¹).mulVecLin
  have q : Function.Injective L :=
    Matrix.mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr (base_unit h e))
  have z : LinearIndependent F (L ∘ (ground A ∘ changedIds e K T)) ↔
      LinearIndependent F (ground A ∘ changedIds e K T) :=
    ⟨fun t => t.of_comp L,fun t => t.map' L (LinearMap.ker_eq_bot.mpr q)⟩
  rw [← z,transformed h,augment_independent (outside e K T)]
  rfl

theorem regular_iff_completed (h : Completed A J S) (e : LocalAxes J S ≃ Fin r)
    (K : Selection p) (u : T ⊆ S) :
    Regular (biForm (minor A e K T)) ↔ Completed A K T := by
  rw [bi_regular,minor_iff h e K u,local_axes_card,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,Completed]
  apply and_congr_right
  intro _
  have := card_sdiff_add_card_inter J K
  have y := card_sdiff_add_card_inter K J
  rw [inter_comm K J] at y
  have := card_sdiff_add_card_eq_card u
  have := h.2
  omega

/-! Choose an ordinary pair to toggle membership. Choose an old
singleton to consume its real coordinate and one dummy coordinate. -/
section
variable {Q : Finset (Fin p ⊕ ↥S)}

abbrev Name (p : ℕ) (S : Selection r) := Fin p ⊕ ↥S
abbrev End (p : ℕ) (S : Selection r) := Name p S × Bool

structure Describes (J K : Selection p) (S T : Selection r)
    (Q : Finset (Name p S)) : Prop where
  fewer : T ⊆ S
  real : ∀ i, Sum.inl i ∈ Q ↔ i ∈ J \ K ∨ i ∈ K \ J
  unit : ∀ i : ↥S, Sum.inr i ∈ Q ↔ i.val ∈ S \ T

theorem describe (J : Selection p) (Q : Finset (Name p S)) :
    ∃ K T, Describes J K S T Q := by
  classical
  let K := univ.filter (fun i => (i ∈ J ∧ Sum.inl i ∉ Q) ∨ (i ∉ J ∧ Sum.inl i ∈ Q))
  let T := S.filter (fun i => ∀ a : i ∈ S, Sum.inr ⟨i,a⟩ ∉ Q)
  refine ⟨K,T,filter_subset _ _,fun i => ?_,fun i => ?_⟩
  · simp only [mem_sdiff,K,mem_filter,mem_univ,true_and]
    tauto
  · simp [T,i.property]

theorem encode (J K : Selection p) (a : T ⊆ S) :
    ∃ Q, Describes J K S T Q := by
  classical
  let Q : Finset (Name p S) := univ.filter
    (Sum.elim (fun i => i ∈ J \ K ∨ i ∈ K \ J) (fun i : ↥S => i.val ∈ S \ T))
  exact ⟨Q,a,fun i => by simp [Q],fun i => by simp [Q]⟩

def realName (i : Fin p) (b : Bool) : End p S := (.inl i,b)
def unitName (p : ℕ) (i : ↥S) : End p S := (.inr i,false)
def dummy (x : End p S) := x.2 = true ∧ ∃ i, x.1 = Sum.inr i
def label (Q : Finset (Name p S)) (x : Ports Q) : End p S := (x.1.val,x.2)
def flagged (Q : Finset (Name p S)) := dummy ∘ label Q

theorem label_inj (Q : Finset (Name p S)) : Function.Injective (label Q) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  simp [label] at h ⊢; exact h

def rowEnd (p : ℕ) {J : Selection p} (x : LocalAxes J S) : End p S :=
  Sum.elim (fun i => realName i.1.val i.2) (unitName p) x

abbrev Removed (J K : Selection p) (S T : Selection r) := LocalAxes (J \ K) (S \ T)
abbrev Inserted (J K : Selection p) := ↥(K \ J) × Bool

def names (J K : Selection p) (S T : Selection r) :
    Removed J K S T ⊕ Inserted J K → End p S :=
  Sum.elim (fun x => rowEnd p (lost J K S T x)) (fun i => realName i.1.val i.2)

theorem names_inj (J K : Selection p) (S T : Selection r) : Function.Injective (names J K S T) := by
  rintro ((⟨i,b⟩|i)|⟨i,b⟩) ((⟨j,c⟩|j)|⟨j,c⟩) h <;>
    simp [names,lost,rowEnd,realName,unitName] at h ⊢
  all_goals first | exact h | have := i.property; have := j.property; simp only [mem_sdiff] at *; grind

/-! Match the physical ports of one selection to the row and
column labels of its exchange minor. -/
section

theorem match_range {X Y Z : Type} {f : X → Z} {g : Y → Z}
    (u : Function.Injective f) (v : Function.Injective g) (q : Set.range f = Set.range g) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  have a (x : X) : ∃ y, g y = f x := by rw [← Set.mem_range,← q]; exact Set.mem_range_self _
  choose l b using a
  have w : Function.Bijective l := by
    constructor
    · intro x y h; exact u (by rw [← b x,← b y,h])
    · intro y
      have t : g y ∈ Set.range f := by rw [q]; exact Set.mem_range_self _
      obtain ⟨x,h⟩ := t
      exact ⟨x,v ((b x).trans h)⟩
  exact ⟨Equiv.ofBijective l w,b⟩

def named (Q : Finset (Name p S)) (x : Rest (flagged Q)) := label Q x.val

theorem named_iff (Q : Finset (Name p S)) (x : End p S) :
    x ∈ Set.range (named Q) ↔ x.1 ∈ Q ∧ ¬dummy x := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val.1.property,v.property⟩
  · rintro ⟨t,e⟩; exact ⟨⟨(⟨x.1,t⟩,x.2),e⟩,rfl⟩

namespace Describes
variable (u : Describes J K S T Q)
include u

theorem match_ends : ∃ a : Removed J K S T ⊕ Inserted J K ≃ Rest (flagged Q),
    ∀ i, named Q (a i) = names J K S T i := by
  apply match_range (g := named Q) (names_inj _ _ _ _) ((label_inj Q).comp Subtype.val_injective)
  ext x
  rw [named_iff]
  constructor
  · rintro ⟨((⟨i,b⟩|i)|⟨i,b⟩),rfl⟩
    · exact ⟨(u.real i).mpr (Or.inl i.property),by simp [dummy,names,rowEnd,lost,realName]⟩
    · exact ⟨(u.unit _).mpr i.property,fun h => Bool.false_ne_true h.1⟩
    · exact ⟨(u.real i).mpr (Or.inr i.property),by simp [dummy,names,realName]⟩
  · rcases x with ⟨i|i,b⟩
    · rintro ⟨w,_⟩
      rcases (u.real i).mp w with h|h
      · exact ⟨.inl (.inl (⟨i,h⟩,b)),rfl⟩
      · exact ⟨.inr (⟨i,h⟩,b),rfl⟩
    · rintro ⟨w,e⟩
      cases b
      · exact ⟨.inl (.inr ⟨i.val,(u.unit i).mp w⟩),rfl⟩
      · exact (e ⟨rfl,i,rfl⟩).elim

end Describes

end

end

end NR53.Ordinary
