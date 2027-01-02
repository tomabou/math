import NR53.Generated
import NR53.Problem

/-! P.2. The active pivot labels form a column basis, with the original
indices. Their number is the matrix rank. -/
set_option autoImplicit false
namespace NR53
open Finset Matrix
variable {F : Type} [Field F] {n w t : ℕ} {X : Grid F}

def block (n w : ℕ) (X : Grid F) : Matrix (Fin n) (Fin w) F :=
  Matrix.of (fun i j => X i.val j.val)

namespace Elim
variable {A : Table F}

def live (n w : ℕ) (A : Table F) := univ.filter (fun i : Fin n => A.1 i.val < w)

omit [Field F] in
@[simp] theorem live_iff (i : Fin n) : i ∈ live n w A ↔ A.1 i.val < w := by
  simp [live]

def pivs (n w : ℕ) (X : Grid F) (A : Table F)
    (k : ↥(live n w A)) (i : Fin n) := X i.val (A.1 k.val.val)

theorem Reduced.inj (a : Reduced n w A) {i j : ℕ} (hi : i < n)
    (hj : j < n) (u : A.1 i < w) (e : A.1 i = A.1 j) : i = j := by
  have h := a.pivot i hi u i hi
  have g := a.pivot j hj (e ▸ u) i hi
  by_contra ne
  rw [e,g,ite_eq_right ne,ite_eq_left rfl] at h
  exact zero_ne_one h

theorem Same.independent (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t) :
    LinearIndependent F (pivs n w X A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  let j := fun l : ↥(live n w A) => A.1 l.val.val
  have ok (l : ↥(live n w A)) : j l < w := (live_iff _).mp l.property
  have e : Relation n X j c := by
    intro i hi
    have b := congrFun hc (⟨i,hi⟩ : Fin n)
    simpa only [pivs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm,j] using b
  have r := (h j (fun l => (ok l).trans_le hw) c).mp e k.val.val k.val.isLt
  rw [sum_eq_single_of_mem k (mem_univ _)] at r
  · have b := a.pivot _ k.val.isLt (ok k) _ k.val.isLt
    simpa only [j,b,ite_true,one_mul] using r
  · intro l _ ne
    have g : k.val.val ≠ l.val.val := fun v => ne (Subtype.ext (Fin.ext v.symm))
    rw [show j l = A.1 l.val.val from rfl,a.pivot _ l.val.isLt (ok l) _ k.val.isLt,
      ite_eq_right g,zero_mul]

theorem Same.span (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t) :
    Submodule.span F (Set.range (block n w X).col) =
      Submodule.span F (Set.range (pivs n w X A)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let z := fun k : Fin n => fun i : Fin n => X i.val (label w A k.val)
    have e : (block n w X).col j = ∑ k : Fin n, A.2 k.val j.val • z k := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,block,of_apply]
      exact (Same.expand h a hw j.isLt i.val i.isLt).trans
        (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [e]
    apply Submodule.sum_mem
    intro k _
    by_cases u : A.1 k.val < w
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨⟨k,(live_iff _).mpr u⟩,?_⟩
      funext i
      simp [pivs,z,label,u]
    · rw [a.inactive _ k.isLt ((a.limit _ k.isLt).antisymm (Nat.le_of_not_lt u))
          _ j.isLt,zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨_,(live_iff _).mp k.property⟩,rfl⟩

theorem Same.rank (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t) :
    (block n w X).rank = (live n w A).card := by
  have e := linearIndependent_iff_card_eq_finrank_span.mp (Same.independent h a hw)
  rw [Matrix.rank_eq_finrank_span_cols,Same.span h a hw]
  simpa only [Fintype.card_coe,Set.finrank] using e.symm

end Elim
end NR53
