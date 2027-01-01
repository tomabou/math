import FastLDMI.Core.Physical
import LDMI.Hole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Auxiliary rows for branch expansion

Let U consist of upper branch pointers and leaf coordinates. A lower
pointer is introduced for every branch. Its row imposes one triangular
equation on U. The alternating contact matrix on U is used only once
and agrees with the stored effective contacts. Elimination is performed
in the proof, never in the algorithm.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry.Cone

abbrev High (H L : Type) := H ⊕ L
abbrev Slot (H L : Type) := High H L ⊕ H

variable {H L K : Type} [Field K]
    {C : Mat (High H L) K} {F : H → High H L → K}

def leaf (i : L) : Slot H L := inl (inr i)
def up (h : H) : Slot H L := inl (inl h)
def low (h : H) : Slot H L := inr h

/-- The order is used only for the triangularity proof. It need not
be recovered from the execution trace. -/
def Triangular (F : H → High H L → K) :=
  ∃ rank : H → ℕ, ∀ i j, F i (inl j) ≠ 0 → rank j < rank i

variable [DecidableEq H] [DecidableEq L]

def row (F : H → High H L → K) (i : H) (x : High H L) :=
  (if x = inl i then 1 else 0) - F i x

def matrix (C : Mat (High H L) K) (F : H → High H L → K) : Mat (Slot H L) K
  | inl i,inl j => C i j
  | inl i,inr j => -row F j i
  | inr i,inl j => row F i j
  | inr _,inr _ => 0

theorem alt (h : Alt C) (F : H → High H L → K) : Alt (matrix C F) := by
  constructor
  · rintro (x|x)
    · exact h.diag _
    · rfl
  · rintro (x|x) (y|y)
    · exact h.skew _ _
    · rfl
    · exact (neg_neg _).symm
    · exact neg_zero.symm

variable [Fintype H] [Fintype L]

def chosen (s : Finset L) : Finset (Slot H L) := (univ.disjSum s).disjSum univ

omit [DecidableEq H] [DecidableEq L] [Fintype L] in
@[simp] theorem up_mem (s : Finset L) (i : H) : up i ∈ chosen s := by simp [up,chosen]
omit [DecidableEq H] [DecidableEq L] [Fintype L] in
@[simp] theorem low_mem (s : Finset L) (i : H) : low i ∈ chosen s := by simp [low,chosen]
omit [DecidableEq H] [DecidableEq L] [Fintype L] in
@[simp] theorem leaf_mem (s : Finset L) (i : L) : leaf (H:=H) i ∈ chosen s ↔ i ∈ s := by
  simp [leaf,chosen]

def Compatible (F : H → High H L → K) (u : High H L → K) :=
  ∀ h, ∑ x, row F h x * u x = 0

theorem compatible_iff (F : H → High H L → K) (u : High H L → K) :
    Compatible F u ↔ ∀ h, u (inl h) = ∑ x, F h x * u x := by
  simp [Compatible,row,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero]

theorem Triangular.unique (tri : Triangular F) {u v : High H L → K}
    (hu : Compatible F u) (hv : Compatible F v) (same : ∀ i, u (inr i) = v (inr i)) :
    ∀ x, u x = v x := by
  obtain ⟨rank,earlier⟩ := tri
  rw [compatible_iff] at hu hv
  have go : ∀ n, ∀ h, rank h < n → u (inl h) = v (inl h) := by
    intro n
    induction n with
    | zero => intro h hl; omega
    | succ n ih =>
      intro h hl
      rw [hu,hv]
      refine sum_congr rfl ?_
      rintro (j|i) _
      · by_cases e : F h (inl j) = 0
        · simp [e]
        have := earlier _ _ e
        rw [ih j (by omega)]
      · rw [same]
  rintro (h|i)
  · exact go _ _ (Nat.lt_succ_self _)
  · exact same _

omit [Fintype L] in
theorem Triangular.dual (tri : Triangular F) {u : H → K}
    (vanish : ∀ h, ∑ j, row F j (inl h) * u j = 0) : ∀ j, u j = 0 := by
  classical
  obtain ⟨rank,earlier⟩ := tri
  by_contra! no
  obtain ⟨i,hi⟩ := no
  let s := univ.filter (fun i => u i ≠ 0)
  obtain ⟨h,hh,last⟩ := exists_max_image s rank ⟨i,by simp [s,hi]⟩
  have eq := vanish h
  simp only [row,inl.injEq,sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,
    sum_ite_eq,mem_univ,ite_true,sub_eq_zero] at eq
  apply (mem_filter.mp hh).2
  rw [eq]
  apply sum_eq_zero
  intro j _
  by_cases z : u j = 0
  · rw [z,mul_zero]
  have := last j (mem_filter.mpr ⟨mem_univ _,z⟩)
  have e : F j (inl h) = 0 := by
    by_contra ne
    exact (Nat.not_lt_of_le this) (earlier _ _ ne)
  rw [e,zero_mul]

theorem low_mv (C : Mat (High H L) K) (F : H → High H L → K)
    (v : Slot H L → K) (h : H) :
    mv (matrix C F) v (low h) = ∑ x, row F h x * v (inl x) := by
  rw [mv,Fintype.sum_sum_type]
  simp [matrix,low]

theorem high_mv (C : Mat (High H L) K) (F : H → High H L → K)
    (v : Slot H L → K) (x : High H L) :
    mv (matrix C F) v (inl x) = mv C (fun i => v (inl i)) x -
      ∑ h, row F h x * v (low h) := by
  rw [mv,Fintype.sum_sum_type]
  simp [matrix,low,neg_mul,sum_neg_distrib,sub_eq_add_neg,mv]

theorem Triangular.reg (tri : Triangular F) (C : Mat (High H L) K) :
    Reg (matrix C F) (chosen ∅) := by
  intro v null
  have comp : Compatible F (fun x => v (inl x)) := fun h => by
    rw [← low_mv C F v h]
    exact null.2 _ (low_mem ..)
  have zero : ∀ x, v (inl x) = 0 := tri.unique comp
    (v:=fun _ => 0) (by simp [Compatible]) (fun i => null.1 _ (by simp [chosen]))
  have back : ∀ h, ∑ j, row F j (inl h) * v (low j) = 0 := by
    intro h
    have u := null.2 _ (up_mem _ h)
    rw [up,high_mv,mv_zero C zero] at u
    exact (sub_eq_zero.mp u).symm
  rintro (x|h)
  · exact zero _
  · exact tri.dual (u:=fun j => v (low j)) back h

end FastLDMI.Numeric.Entry.Cone
