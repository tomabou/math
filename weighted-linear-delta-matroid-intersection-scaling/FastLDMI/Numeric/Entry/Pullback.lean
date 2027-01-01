import FastLDMI.Numeric.Entry.Boundary

/-!
# Eliminating branch pointers in the proof

The lifted coordinate columns are determined uniquely from the lower
rows. The induced physical matrix is the pullback of all local contacts
along this lift. Its regular subsets are exactly the completions of the
auxiliary matrix, even when a selected leaf submatrix is singular.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry.Cone

variable {H L K : Type} [Field K] [DecidableEq H] [DecidableEq L]
    [Fintype H] [Fintype L] {C : Mat (High H L) K}
    {F : H → High H L → K} {D : L → High H L → K}
    {z : Slot H L → K} {s : Finset L}

def pull (C : Mat (High H L) K) (D : L → High H L → K) : Mat L K :=
  fun i j => ∑ x, D i x * mv C (D j) x

/-- D has the identity at leaf coordinates, and at a branch its
row is the indicated linear combination of already formed rows. -/
structure Lift (F : H → High H L → K) (D : L → High H L → K) : Prop where
  tri : Triangular F
  leaf : ∀ i j, D i (inr j) = basis i j
  branch : ∀ i h, D i (inl h) = ∑ x, F h x * D i x

def compose (D : L → High H L → K) (v : L → K) (x : High H L) :=
  ∑ i, D i x * v i

def constrained (C : Mat (High H L) K) (F : H → High H L → K)
    (z : Slot H L → K) := ∀ a ∈ chosen ∅, mv (matrix C F) z a = 0

namespace Lift

variable (h : Lift F D)
include h

theorem comp (v : L → K) : Compatible F (compose D v) := by
  rw [compatible_iff]
  intro j
  unfold compose
  simp only [h.branch,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun i _ => mul_assoc .. 

theorem image (hz : constrained C F z) :
    ∀ x, z (inl x) = compose D (fun i => z (Cone.leaf i)) x := by
  apply h.tri.unique (u:=fun x => z (inl x)) _ (h.comp _)
  · intro j
    simp [compose,h.leaf,basis,Cone.leaf]
  · intro j
    rw [← low_mv C F z j]
    exact hz _ (low_mem ..)

omit h [DecidableEq H] [DecidableEq L] in
theorem pull_mv (C : Mat (High H L) K) (D : L → High H L → K) (v : L → K) (i : L) :
    mv (pull C D) v i = ∑ x, D i x * mv C (compose D v) x := by
  unfold mv pull
  simp only [mv,sum_mul,mul_sum,compose,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem row_orth (i : L) (z : Slot H L → K) :
    (∑ x, D i x * mv (matrix C F) z (inl x)) =
      ∑ x, D i x * mv C (fun y => z (inl y)) x := by
  simp only [high_mv,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x j => D i x * (row F j x * z (low j)))]
  have relation : Compatible F (D i) := (compatible_iff ..).mpr (h.branch i)
  have e (j : H) : ∑ x, D i x * (row F j x * z (low j)) = 0 := by
    rw [← zero_mul (z (low j)),← relation j,sum_mul]
    exact sum_congr rfl (fun x _ => by ac_rfl)
  simp [e]

theorem effective (hz : constrained C F z) (i : L) :
    mv (pull C D) (fun j => z (Cone.leaf j)) i = mv (matrix C F) z (Cone.leaf i) := by
  rw [pull_mv,← funext (h.image hz),← h.row_orth,Fintype.sum_sum_type]
  have zero (j : H) : mv (matrix C F) z (inl (inl j)) = 0 := hz _ (up_mem _ _)
  simp [zero,h.leaf,basis,Cone.leaf]

end Lift

theorem constrained_of_null (hz : Null (matrix C F) (chosen s) z) : constrained C F z := by
  intro x hx
  exact hz.2 x ((disjSum_mono (disjSum_mono Subset.rfl (empty_subset s)) Subset.rfl) hx)

theorem extension (altC : Alt C) (tri : Triangular F) (v : L → K) :
    ∃ z, constrained C F z ∧ ∀ i, z (leaf i) = v i := by
  let u : Slot H L → K
    | inl (inr x) => v x
    | _ => 0
  obtain ⟨y,supp,eq⟩ := (tri.reg C).solve (alt altC F) (mv (matrix C F) u)
  refine ⟨fun x => u x - 1 * y x,?_,?_⟩
  · intro a ha
    rw [mv_sub,eq a ha,one_mul,sub_self]
  · intro i
    change v i - 1 * y (leaf i) = v i
    rw [supp (leaf i) (by simp),mul_zero,sub_zero]

theorem regular (altC : Alt C) (h : Lift F D) (s : Finset L) :
    Reg (matrix C F) (chosen s) ↔ Reg (pull C D) s := by
  constructor
  · intro ok v null
    obtain ⟨z,hz,eq⟩ := extension altC h.tri v
    have big : Null (matrix C F) (chosen s) z := by
      constructor
      · rintro ((j|i)|j) no
        · exact (no (up_mem ..)).elim
        · change z (leaf i) = 0
          rw [eq,null.1 i (fun hi => no ((leaf_mem ..).mpr hi))]
        · exact (no (low_mem ..)).elim
      · rintro ((j|i)|j) hi
        · exact hz _ (up_mem ..)
        · change mv (matrix C F) z (leaf i) = 0
          rw [← h.effective hz,funext eq]
          exact null.2 i ((leaf_mem ..).mp hi)
        · exact hz _ (low_mem ..)
    exact fun i => (eq i).symm.trans (ok _ big _)
  · intro ok z hz
    have aux := constrained_of_null hz
    have old : Null (pull C D) s (fun i => z (leaf i)) := by
      refine ⟨fun i hi => hz.1 _ (by simp [hi]),?_⟩
      intro i hi
      rw [h.effective aux]
      exact hz.2 _ ((leaf_mem ..).mpr hi)
    apply h.tri.reg C z
    refine ⟨?_,aux⟩
    rintro ((j|i)|j) no
    · exact (no (up_mem ..)).elim
    · exact ok _ old i
    · exact (no (low_mem ..)).elim

end FastLDMI.Numeric.Entry.Cone
