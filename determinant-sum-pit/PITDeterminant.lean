import AlgorithmData

/-!
# Computing a numerical determinant by row replacement

No determinant primitive is needed. Starting with a nonsingular matrix,
replace one row by the next unit row, then move it into place. The chosen
inverse entry and a swap sign give the ratio of consecutive determinants.
Matrix entries are copied, zero or one throughout the loop.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT.Det
open Algorithm
open scoped Classical
variable {m : ℕ} {F : Type} [Field F]

abbrev Pair (m : ℕ) := Fin m × Fin m
abbrev State (m : ℕ) (F : Type) := ℕ × Mat m m F × F
abbrev Work (m : ℕ) (F : Type) := State m F × Mat m m F

def next (M : Mat m m F) (k i : Fin m) : Mat m m F :=
  Matrix.of fun a b =>
    if a = k then (if b = k then 1 else 0)
    else if a = i then M k b else M a b

def signed (G : Mat m m F) (k i : Fin m) : F :=
  if k = i then G k i else -(G k i)

def candidate (w : Work m F) (p : Pair m) : Option (Pair m) :=
  if decide (p.1.val = w.1.1) then
    if decide (p.2.val < w.1.1) then none
    else if decide (w.2 p.1 p.2 = 0) then none else some p
  else none

def find (w : Work m F) : Option (Pair m) := Index.scan (candidate w)

def advance (w : Work m F) (p : Pair m) : State m F :=
  (w.1.1+1, next w.1.2.1 p.1 p.2, w.1.2.2 * signed w.2 p.1 p.2)

def update (w : Work m F) := (find w).elim w.1 (advance w)
def step (v : State m F) := update (v, pivot v.2.1)
def start (M : Mat m m F) : State m F := (0,M,1)
def loop (M : Mat m m F) (k : ℕ) := (step^[k]) (start M)

def compute (M : Mat m m F) : F :=
  if decide (M.rank = m) then (loop M m).2.2⁻¹ else 0

lemma next_eq (M : Mat m m F) (k i : Fin m) :
    next M k i = (M.updateRow i (Pi.single k 1)).submatrix (Equiv.swap k i) id := by
  ext a b
  rw [Matrix.submatrix_apply]
  by_cases ak : a = k
  · subst a
    simp [next,Pi.single_apply]
  · by_cases ai : a = i
    · subst a
      simp [next,ak,Matrix.updateRow_ne (Ne.symm ak)]
    · simp [next,ak,ai,Equiv.swap_apply_of_ne_of_ne ak ai]

lemma next_det {M : Mat m m F} (h : M.det ≠ 0) (k i : Fin m) :
    (next M k i).det = M.det * signed (pivot M) k i := by
  have e : M.det * pivot M k i = M.adjugate k i := by
    rw [pivot, LA.solve_inv 0 h, Matrix.inv_def, Matrix.smul_apply,
      smul_eq_mul, Ring.inverse_eq_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [next_eq, Matrix.det_permute, ← Matrix.adjugate_apply, ← e]
  by_cases eq : k = i
  · subst i
    simp [signed]
  · simp [Equiv.Perm.sign_swap eq, signed, eq]

def Fixed (M : Mat m m F) (k : ℕ) : Prop :=
  ∀ i : Fin m, i.val < k → ∀ j, M i j = (1 : Mat m m F) i j

lemma fixed_next {M : Mat m m F} {k i : Fin m} (h : Fixed M k.val) (le : k.val ≤ i.val) :
    Fixed (next M k i) (k.val+1) := by
  intro a lt b
  by_cases ak : a = k
  · subst a
    simp [next,Matrix.one_apply,eq_comm]
  · have ne := mt Fin.ext ak
    have ai : a ≠ i := by rintro rfl; omega
    simp only [next,Matrix.of_apply,if_neg ak,if_neg ai]
    exact h a (by omega) b

lemma find_some {w : Work m F} {p : Pair m} (h : find w = some p) :
    p.1.val = w.1.1 ∧ w.1.1 ≤ p.2.val ∧ w.2 p.1 p.2 ≠ 0 := by
  obtain ⟨q,_,e⟩ := List.exists_of_findSome?_eq_some (show
    (Index.enum (Pair m)).findSome? (candidate w) = some p from h)
  simp [candidate] at e
  grind

lemma find_exists {v : State m F} (h : v.2.1.det ≠ 0) (hv : Fixed v.2.1 v.1)
    (lt : v.1 < m) : ∃ p, find (v,pivot v.2.1) = some p := by
  let M := v.2.1
  let k : Fin m := ⟨v.1,lt⟩
  cases e : find (v,pivot v.2.1) with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have eq : pivot M * M = 1 := by
      rw [pivot, LA.solve_inv 0 h, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
    have zz : (pivot M * M) k k = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases a : i.val < v.1
      · have ne : i ≠ k := fun h => (lt_irrefl v.1) (h ▸ a : k.val < v.1)
        rw [show M i k = _ from hv i a k, Matrix.one_apply_ne ne, mul_zero]
      · have no := List.findSome?_eq_none_iff.mp (show
          (Index.enum (Pair m)).findSome? (candidate (v,pivot M)) = none from e)
          (k,i) (Index.mem_enum _)
        have zero : pivot M k i = 0 := by simpa [candidate,k,a] using no
        rw [zero, zero_mul]
    rw [eq,Matrix.one_apply_eq] at zz
    exact (one_ne_zero zz).elim

/-- After k rounds the running product is det(current)/det(original).
The same k is stored as the pivot index and the number of fixed rows. -/
theorem invariant {M : Mat m m F} (reg : M.det ≠ 0) (k : ℕ) (le : k ≤ m) :
    let v := loop M k
    v.1 = k ∧ Fixed v.2.1 k ∧ v.2.1.det ≠ 0 ∧ v.2.1.det = M.det * v.2.2 := by
  induction k with
  | zero =>
    change (0 : ℕ) = 0 ∧ Fixed M 0 ∧ M.det ≠ 0 ∧ M.det = M.det * 1
    exact ⟨rfl,fun i h => (Nat.not_lt_zero _ h).elim,reg,(mul_one _).symm⟩
  | succ k ih =>
    let v := loop M k
    obtain ⟨a,b,h,e⟩ := ih (Nat.le_of_succ_le le)
    change v.1 = k at a
    change Fixed v.2.1 k at b
    change v.2.1.det ≠ 0 at h
    change v.2.1.det = M.det * v.2.2 at e
    have l : v.1 < m := by omega
    obtain ⟨⟨j,i⟩,found⟩ := find_exists h (a.symm ▸ b) l
    obtain ⟨hj,hi,nz⟩ := find_some found
    have jk : j.val = k := hj.trans a
    have fixed : Fixed (next v.2.1 j i) (k+1) := by
      rw [← jk]
      exact fixed_next (by rwa [jk]) (show j.val ≤ i.val from hj.le.trans hi)
    have nz' : signed (pivot v.2.1) j i ≠ 0 := by
      unfold signed
      split
      · exact nz
      · exact neg_ne_zero.mpr nz
    have turn : loop M (k+1) = advance (v,pivot v.2.1) (j,i) := by
      change (step^[k+1]) (start M) = _
      rw [Function.iterate_succ_apply']
      change (find (v,pivot v.2.1)).elim v (advance (v,pivot v.2.1)) = _
      rw [found]
      rfl
    rw [turn]
    refine ⟨congrArg Nat.succ a,fixed,?_,?_⟩
    · change (next v.2.1 j i).det ≠ 0
      rw [next_det h]
      exact mul_ne_zero h nz'
    · change (next v.2.1 j i).det = M.det * (v.2.2 * signed (pivot v.2.1) j i)
      rw [next_det h,e,mul_assoc]

theorem correct (M : Mat m m F) : compute M = M.det := by
  have full : M.rank = m ↔ M.det ≠ 0 := by simpa using rankDet M
  by_cases h : M.rank = m
  · obtain ⟨_,fix,_,e⟩ := invariant (full.mp h) m le_rfl
    have last : (loop M m).2.1 = 1 := Matrix.ext fun i j => fix i i.isLt j
    rw [last, Matrix.det_one] at e
    simp only [compute, h, decide_true, if_true]
    exact (eq_inv_of_mul_eq_one_left e.symm).symm
  · simp [compute,h,not_ne_iff.mp (mt full.mpr h)]

section Heights
variable [Height F] {H B : ℕ}

def Bounded (H B : ℕ) (v : State m F) := MBound H v.2.1 ∧ ht v.2.2 ≤ B

theorem pivot_height {M : Mat m m F} (h : MBound H M) :
    MBound (invHeight m H) (pivot M) := by
  intro i j
  simpa only [Fintype.card_fin,pivot] using LA.ht_solveG 0 h i j

theorem signed_height {G : Mat m m F} (h : MBound B G) (k i : Fin m) :
    ht (signed G k i) ≤ B := by
  unfold signed
  split <;> simpa using h k i

theorem step_height {v : State m F} (h : Bounded H B v) :
    Bounded H (B + invHeight m H) (step v) := by
  unfold step update
  cases find (v,pivot v.2.1) with
  | none => exact ⟨h.1,h.2.trans (Nat.le_add_right _ _)⟩
  | some p =>
    refine ⟨?_,(ht_mul _ _).trans
      (Nat.add_le_add h.2 (signed_height (pivot_height h.1) p.1 p.2))⟩
    intro i j
    change ht (next v.2.1 p.1 p.2 i j) ≤ H
    simp only [next,Matrix.of_apply]
    split_ifs <;> first | exact h.1 _ _ | simp

theorem loop_height {M : Mat m m F} (h : MBound H M) (k : ℕ) :
    Bounded H (k * invHeight m H) (loop M k) := by
  induction k with
  | zero => exact ⟨h,by change ht (1 : F) ≤ _; simp⟩
  | succ k ih =>
    rw [loop,Function.iterate_succ_apply',Nat.succ_mul]
    exact step_height ih

end Heights
end BoundedRank.PIT.Det
