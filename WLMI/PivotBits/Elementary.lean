import WLMI.Spec

/-!
# Dictionary pivots and residual sweeps

A row-normalized pivot is an invertible row map. A residual sweep is
the same operation with one more row hidden. These statements require
no assumptions about how the pivot indices were selected.
-/
noncomputable section
namespace WLMI.PivotBits
open Matrix Finset
variable {I J K : Type} [Field K] [DecidableEq I]

def turn (A : Matrix I J K) (i : I) (e : J) : Matrix I J K :=
  .of fun u f => if u = i then A i f / A i e else A u f - A u e * (A i f / A i e)

def wipe (A : Matrix I J K) (i : I) (e : J) : Matrix I J K :=
  .of fun u f => A u f - A u e * (A i f / A i e)

def shift (A : Matrix I J K) (i : I) (e : J) : Matrix I I K :=
  .of fun u v => if u = i then (if v = i then (A i e)⁻¹ else 0)
    else (if v = u then 1 else 0) - (if v = i then A u e / A i e else 0)

def pad (A : Matrix I J K) : Matrix I (J ⊕ I) K :=
  .of fun i e => Sum.elim (A i) ((1 : Matrix I I K) i) e

theorem shift_mul [Fintype I] (A : Matrix I J K) (i : I) (e : J) :
    shift A i e * A = turn A i e := by
  ext u f
  by_cases h : u = i
  · subst u
    simp [Matrix.mul_apply,shift,turn,div_eq_mul_inv,mul_comm]
  · simp [Matrix.mul_apply,shift,turn,h,sub_mul,ite_mul,sum_sub_distrib,div_eq_mul_inv]
    ring

theorem turn_keep {A : Matrix I J K} {b : I → J}
    (hb : A.submatrix id b = 1) {i : I} {e : J} (h : A i e ≠ 0) :
    (turn A i e).submatrix id (Function.update b i e) = 1 := by
  have h' (u v : I) : A u (b v) = if u = v then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M : Matrix I I K => M u v) hb
  ext u v
  by_cases hv : v = i
  · subst v
    simp [turn,div_self h,Matrix.one_apply]
  · by_cases hu : u = i
    · subst u
      simp [turn,Function.update_of_ne hv,h',Ne.symm hv]
    · simp [turn,Function.update_of_ne hv,h',Ne.symm hv,hu,Matrix.one_apply]

theorem shift_det [Fintype I] {A : Matrix I J K} {b : I → J}
    (hb : A.submatrix id b = 1) {i : I} {e : J} (h : A i e ≠ 0) :
    (shift A i e).det ≠ 0 := by
  have hu : shift A i e * A.submatrix id (Function.update b i e) = 1 := by
    rw [← turn_keep hb h,← shift_mul]
    ext u v
    simp [Matrix.mul_apply]
  apply left_ne_zero_of_mul
  rw [← Matrix.det_mul,hu,Matrix.det_one]
  exact one_ne_zero

/-- Entries set to zero on retired rows. -/
def Mask (A : Matrix I J K) (D : Matrix I (J ⊕ I) K) : Prop :=
  ∀ u, (∀ f, A u f = 0) ∨ ∀ f, A u f = D u (.inl f)

theorem Mask.turn_or_wipe {A : Matrix I J K} {D : Matrix I (J ⊕ I) K}
    (m : Mask A D) {i : I} {e : J} (h : A i e ≠ 0) :
    D i (.inl e) ≠ 0 ∧ Mask (turn A i e) (turn D i (.inl e)) ∧
      Mask (wipe A i e) (turn D i (.inl e)) := by
  have hi := (m i).resolve_left fun hz => h (hz e)
  have ht : Mask (turn A i e) (turn D i (.inl e)) := by
    intro u
    rcases m u with hu|hu
    · have hne : u ≠ i := by rintro rfl; exact h (hu e)
      left; intro f; simp [turn,hne,hu]
    · right; intro f; simp [turn,hu,hi]
  refine ⟨(hi e) ▸ h,ht,fun u => ?_⟩
  by_cases hu : u = i
  · subst u; left; intro f
    simp only [wipe, Matrix.of_apply]
    rw [mul_div_cancel₀ _ h,sub_self]
  · simpa only [turn,wipe, Matrix.of_apply, ite_eq_right hu] using ht u

/-- Keep the order of an arbitrary run of row pivots and Schur updates. -/
inductive Trace (A : Matrix I J K) : Matrix I J K → Prop
  | start : Trace A A
  | pivot {D : Matrix I J K} (h : Trace A D) (i : I) (e : J) (hne : D i e ≠ 0) :
      Trace A (turn D i e)
  | vanish {D : Matrix I J K} (h : Trace A D) (i : I) (e : J) (hz : D i e = 0) :
      Trace A (turn D i e)
  | residual {D : Matrix I J K} (h : Trace A D) (i : I) (e : J) :
      Trace A (wipe D i e)

theorem Trace.frame [Fintype I] {A D : Matrix I J K} (h : Trace A D) :
    ∃ (T : Matrix I I K) (b : I → J ⊕ I), T.det ≠ 0 ∧
      (T * pad A).submatrix id b = 1 ∧ Mask D (T * pad A) := by
  induction h with
  | start =>
    refine ⟨1,Sum.inr,by simp,?_,?_⟩
    · rw [Matrix.one_mul]; rfl
    · rw [Matrix.one_mul]; exact fun _ => .inr fun _ => rfl
  | pivot h i e hn ih =>
    obtain ⟨T,b,ht,hb,hm⟩ := ih
    obtain ⟨h₀,h₁,_⟩ := hm.turn_or_wipe hn
    refine ⟨shift (T * pad A) i (.inl e) * T,Function.update b i (.inl e),?_,?_,?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero (shift_det hb h₀) ht
    · rw [Matrix.mul_assoc,shift_mul]; exact turn_keep hb h₀
    · rw [Matrix.mul_assoc,shift_mul]; exact h₁
  | @vanish D h i e hz ih =>
    obtain ⟨T,b,ht,hb,hm⟩ := ih
    refine ⟨T,b,ht,hb,fun u => ?_⟩
    by_cases hu : u = i
    · left; intro f; simp [turn,hz,hu]
    · simpa only [turn,Matrix.of_apply,ite_eq_right hu,hz,div_zero,mul_zero,sub_zero] using hm u
  | @residual D h i e ih =>
    by_cases hn : D i e = 0
    · have eq : wipe D i e = D := by ext u f; simp [wipe,hn]
      rwa [eq]
    obtain ⟨T,b,ht,hb,hm⟩ := ih
    obtain ⟨h₀,_,h₂⟩ := hm.turn_or_wipe hn
    refine ⟨shift (T * pad A) i (.inl e) * T,Function.update b i (.inl e),?_,?_,?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero (shift_det hb h₀) ht
    · rw [Matrix.mul_assoc,shift_mul]; exact turn_keep hb h₀
    · rw [Matrix.mul_assoc,shift_mul]; exact h₂

/-- The totalized fallback pivot deletes its row when the pivot is zero. -/
theorem Trace.total {A D : Matrix I J K} (h : Trace A D) (i : I) (e : J) :
    Trace A (turn D i e) := by
  by_cases hz : D i e = 0
  · exact h.vanish i e hz
  · exact h.pivot i e hz

end WLMI.PivotBits
