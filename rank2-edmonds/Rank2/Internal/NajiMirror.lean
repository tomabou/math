import Rank2.Internal.NajiGeometry
/-! Reversing the open segment of a chord realizes local complementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {a b x y z : ℕ}

def mirror (a b x : ℕ) := if a < x ∧ x < b then a+b-x else x

theorem mirror_inj (a b : ℕ) : Function.Injective (mirror a b) := by
  intro i j
  unfold mirror
  split <;> split <;> omega

theorem mirror_before (h : x ≠ y) :
    before (mirror a b x) (mirror a b y) =
      before x y + test (a < x ∧ x < b) * test (a < y ∧ y < b) := by
  by_cases hx : a < x ∧ x < b <;> by_cases hy : a < y ∧ y < b
  · rw [test_one.mpr hx,test_one.mpr hy,one_mul,add_comm,← sub_bit,← before_rev h.symm]
    simp only [before,test_eq,mirror,hx,hy,true_and,ite_true]
    omega
  · rw [test_zero.mpr hy,mul_zero,add_zero]
    simp only [before,test_eq,mirror,hx,hy,true_and,ite_true,ite_false]
    omega
  · rw [test_zero.mpr hx,zero_mul,add_zero]
    simp only [before,test_eq,mirror,hx,hy,true_and,ite_true,ite_false]
    omega
  · simp [mirror,hx,hy,test]

theorem mirror_chord {i j k l : ℕ} (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    chord (mirror a b i) (mirror a b j) (mirror a b k) (mirror a b l) =
      chord i j k l + (test (a < i ∧ i < b) - test (a < j ∧ j < b)) *
        (test (a < k ∧ k < b) - test (a < l ∧ l < b)) := by
  rw [chord_eq,chord_eq,mirror_before ik,mirror_before il,mirror_before jk,mirror_before jl]
  ring

variable {V : Type} {E F : V → V → Prop} {p m : V → ℕ} {v i j : V}

theorem Diagram.segment (q : Diagram E p m) (h : ∀ i, p i < m i) (v i : V) :
    test (p v < p i ∧ p i < m v) - test (p v < m i ∧ m i < m v) = test (E v i) := by
  by_cases e : i = v
  · subst i
    have hv : ¬ E v v := fun e => q.ne e rfl
    simp [test,hv]
  · have r := q.chord v i (Ne.symm e)
    rwa [Naji.chord,span_linear (h v) (q.apart i v),span_linear (h v) (q.right.ne e)] at r

theorem test_flip (E : V → V → Prop) (v : V) (h : i ≠ j) :
    test (flip E v i j) = test (E i j) + test (E v i)*test (E v j) := by
  by_cases a : E i j <;> by_cases b : E v i <;> by_cases c : E v j <;>
    simp [flip,test,h,a,b,c,twice]

theorem Diagram.mirror (q : Diagram E p m) (h : ∀ i, p i < m i) (v : V) :
    Diagram (flip E v) (Naji.mirror (p v) (m v) ∘ p) (Naji.mirror (p v) (m v) ∘ m) := by
  refine ⟨(mirror_inj _ _).comp q.left,(mirror_inj _ _).comp q.right,
    fun i j => (mirror_inj _ _).ne (q.apart i j),?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    have hv : ¬ E i i := fun e => q.ne e rfl
    simp [flip,hv]
  simp only [Function.comp_apply,mirror_chord (q.left.ne e) (q.apart i j)
    (q.apart j i).symm (q.right.ne e),q.segment h,q.chord i j e,← test_flip E v e,
    test_one,and_iff_right (show i ≠ j from e)]

theorem Via.word (r : Via E F) (q : ∃ w, Word E w) : ∃ w, Word F w := by
  induction r with
  | refl => exact q
  | step _ v ih =>
    obtain ⟨w,o⟩ := ih
    exact (o.diagram.mirror o.order v).word

end Rank2.Internal.Naji
