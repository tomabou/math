import NR53.Graded

/-! A color may be a pair consisting of side and integer price.
The argument does not require the endpoints of a candidate to be
of opposite colors. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H C : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {γ : I → C} {σ : C → C}
  {q : C} {k : H} {i j : I} {x : I → F}

theorem graded_W [Fintype U] (a : Graded D.B γ σ) (e : Function.Involutive σ)
    (h : ∀ i, D.c i ≠ 0 → γ i = q) (r : C) (u : x ∈ R.W univ D.c) :
    slice γ r x ∈ R.W univ D.c := by
  intro z hz
  rw [← slice_dot]
  apply u
  intro T p b
  exact hz T p ((a.sub (R.port T)).test (z := z ∘ R.port T) (r := r)
    (D.form.pull _) e (c := D.c ∘ R.port T) (q := q) (fun i => h _) b)

namespace Resolution
variable [Fintype U] (E : R.Resolution)

def onPart (k : H) (x : I → F) := ∀ i, ¬E.together k (R.ofAxis i) → x i = 0
def offPart (k : H) (x : I → F) := ∀ i, E.together k (R.ofAxis i) → x i = 0

theorem atom (b : E.row k i ≠ 0) : E.together k (R.ofAxis i) :=
  by by_contra h; exact b (E.supported k i h)

theorem in_space (b : E.full k) (u : E.onPart k x) (h : E.row k ⬝ᵥ x = 0) :
    x ∈ R.W univ D.c := by
  apply (E.span x).mpr
  constructor
  · intro l _
    by_cases m : E.together k l
    · rwa [← E.agree m]
    · apply sum_eq_zero
      intro i _
      by_cases a : E.row l i = 0
      · rw [a,zero_mul]
      · rw [u i (fun p => m (E.eqv.trans p (E.eqv.symm (E.atom a)))),mul_zero]
  · intro i d _
    exact u i (fun p => d ((E.same p).mp b))

def diff (k : H) (i j : I) := E.row k j • axis F i - E.row k i • axis F j

theorem diff_on (p : E.together k (R.ofAxis i)) (u : E.together k (R.ofAxis j)) :
    E.onPart k (E.diff k i j) := by
  intro l h
  have a : l ≠ i := by rintro rfl; exact h p
  have b : l ≠ j := by rintro rfl; exact h u
  simp [diff,axis,a,b]

theorem diff_orth (k : H) (i j : I) : E.row k ⬝ᵥ E.diff k i j = 0 := by
  rw [diff,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

theorem one_grade (a : Graded D.B γ σ) (e : Function.Involutive σ)
    (h : ∀ i, D.c i ≠ 0 → γ i = q) (b : E.full k) (p : E.row k i ≠ 0)
    (v : E.row k j ≠ 0) : γ i = γ j := by
  by_contra n
  have s := E.in_space b (E.diff_on (E.atom p) (E.atom v)) (E.diff_orth k i j)
  have r := ((E.span _).mp (graded_W a e h (γ j) s)).1 k b
  rw [← slice_dot,diff,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul,smul_eq_mul] at r
  simp [slice,n,p,v] at r

end Resolution
end NR53.Skew.Hubs
