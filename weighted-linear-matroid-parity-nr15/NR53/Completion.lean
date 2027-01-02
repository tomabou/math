import NR53.Problem
import Mathlib.LinearAlgebra.Prod

/-! W.1. Completing by unit columns, including at rank zero.
All choices made by basis extension below are used only in the comparison
with a competitor. The algorithm need not find that competitor. -/

set_option autoImplicit false
namespace NR53
open Matrix Finset Module
variable {F : Type} [Field F] {r p : ℕ}

abbrev LocalAxes (J : Selection p) (S : Selection r) := (↥J × Bool) ⊕ ↥S

noncomputable def augmented (A : Mat F r p) (J : Selection p) (S : Selection r) :
    LocalAxes J S → Fin r → F :=
  Sum.elim (selected A J).col (fun i => Pi.basisFun F (Fin r) i.val)

def Completed (A : Mat F r p) (J : Selection p) (S : Selection r) : Prop :=
  LinearIndependent F (augmented A J S) ∧ 2*J.card + S.card = r

theorem Completed.free {A : Mat F r p} {J : Selection p} {S : Selection r}
    (h : Completed A J S) : Free A J := by
  exact free_iff.mpr (linearIndependent_sum.mp h.1).1

theorem local_axes_card (J : Selection p) (S : Selection r) :
    Fintype.card (LocalAxes J S) = 2*J.card + S.card := by
  simp [LocalAxes, Nat.mul_comm]

theorem local_columns_le {A : Mat F r p} {J : Selection p} {S : Selection r}
    (h : LinearIndependent F (augmented A J S)) :
    2 * J.card + S.card ≤ r := by
  simpa only [local_axes_card,finrank_pi,Fintype.card_fin] using h.fintype_card_le_finrank

private theorem extend_units {ι : Type} [Fintype ι] (v : ι → Fin r → F)
    (h : LinearIndependent F v) :
    ∃ S : Selection r,
      LinearIndependent F (Sum.elim v (fun i : ↥S => Pi.basisFun F (Fin r) i.val)) ∧
      Fintype.card ι + S.card = r := by
  classical
  let u := Pi.basisFun F (Fin r)
  let w : ι ⊕ Fin r → Fin r → F := Sum.elim v u
  have h₀ : LinearIndepOn F w (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective w).mpr h
  obtain ⟨T,_,inside,hs,hT⟩ := exists_linearIndepOn_extension h₀ (Set.subset_univ _)
  let S := univ.filter (fun i : Fin r => (Sum.inr i : ι ⊕ Fin r) ∈ T)
  let g : ι ⊕ ↥S → ι ⊕ Fin r := Sum.map id Subtype.val
  have inj : Function.Injective g := by
    rintro (a|a) (b|b) e <;> simp [g] at e ⊢ <;> exact e
  have hr : Set.range g = T := by
    ext x
    cases x with
    | inl a =>
      exact iff_of_true ⟨Sum.inl a,rfl⟩ (inside ⟨a,rfl⟩)
    | inr b =>
      constructor
      · rintro ⟨a,ha⟩
        rcases a with a|a
        · contradiction
        · have he : a.val = b := Sum.inr.inj ha
          rw [← he]
          exact (mem_filter.mp a.property).2
      · intro hb
        exact ⟨Sum.inr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩,rfl⟩
  have li : LinearIndependent F (w ∘ g) :=
    (linearIndepOn_range_iff inj w).mp (by rw [hr]; exact hT)
  have eq : w ∘ g = Sum.elim v (fun i : ↥S => u i.val) := by
    funext i
    cases i <;> rfl
  refine ⟨S,eq ▸ li,?_⟩
  have sp : Submodule.span F (Set.range (w ∘ g)) = ⊤ := by
    rw [Set.range_comp,hr]
    apply top_unique
    rw [← u.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs ⟨Sum.inr i,Set.mem_univ _,rfl⟩
  have hc := linearIndependent_iff_card_eq_finrank_span.mp li
  rw [Set.finrank,sp,finrank_top,finrank_pi,Fintype.card_fin,
    Fintype.card_sum,Fintype.card_coe] at hc
  exact hc

theorem Free.complete {A : Mat F r p} {J : Selection p} (h : Free A J) :
    ∃ S : Selection r, Completed A J S := by
  obtain ⟨S,hi,hc⟩ := extend_units _ (free_iff.mp h)
  refine ⟨S,hi,?_⟩
  simpa [Nat.mul_comm] using hc

/-- Columns in both copies are embedded by the two inclusions into the
direct product. Each index of S contributes a unit column in each copy. -/
noncomputable def doubled (A : Mat F r p) (J K : Selection p) (S : Selection r) :
    LocalAxes J S ⊕ LocalAxes K S → (Fin r → F) × (Fin r → F) :=
  Sum.elim (LinearMap.inl F _ _ ∘ augmented A J S) (LinearMap.inr F _ _ ∘ augmented A K S)

theorem doubled_independent {A : Mat F r p} {J K : Selection p} {S : Selection r} :
    LinearIndependent F (doubled A J K S) ↔
    LinearIndependent F (augmented A J S) ∧ LinearIndependent F (augmented A K S) := by
  constructor
  · intro h
    obtain ⟨l,k,_⟩ := linearIndependent_sum.mp h
    exact ⟨LinearIndependent.of_comp (LinearMap.inl F (Fin r → F) (Fin r → F)) l,
      LinearIndependent.of_comp (LinearMap.inr F (Fin r → F) (Fin r → F)) k⟩
  · rintro ⟨l,k⟩
    have hl := l.map' (LinearMap.inl F (Fin r → F) (Fin r → F)) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
    have hk := k.map' (LinearMap.inr F (Fin r → F) (Fin r → F)) (LinearMap.ker_eq_bot.mpr LinearMap.inr_injective)
    apply hl.sum_type hk
    apply LinearMap.disjoint_inl_inr.mono
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩

/-- Original pair IDs for the first and second copies and row IDs for the connectors. -/
structure Choice (r p : ℕ) where
  left : Selection p
  right : Selection p
  links : Selection r

def Full (A : Mat F r p) (B : Choice r p) : Prop :=
  LinearIndependent F (doubled A B.left B.right B.links) ∧
    B.left.card + B.right.card + B.links.card = r

theorem full_iff {A : Mat F r p} {B : Choice r p} :
    Full A B ↔ Completed A B.left B.links ∧ Completed A B.right B.links := by
  rw [Full,doubled_independent]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    have hl := local_columns_le h
    have hr := local_columns_le k
    exact ⟨⟨h,by omega⟩,⟨k,by omega⟩⟩
  · rintro ⟨⟨h,e⟩,⟨k,f⟩⟩
    exact ⟨⟨h,k⟩,by omega⟩

theorem Free.lift {A : Mat F r p} {J : Selection p} (h : Free A J) :
    ∃ S : Selection r, Full A ⟨J,J,S⟩ := by
  obtain ⟨S,hs⟩ := h.complete
  exact ⟨S,full_iff.mpr ⟨hs,hs⟩⟩

theorem all_links (A : Mat F r p) : Full A ⟨∅,∅,univ⟩ := by
  obtain ⟨S,h⟩ := (free_empty A).lift
  have hS : S = univ := eq_univ_of_card S (by simpa using h.2)
  exact hS ▸ h

end NR53
