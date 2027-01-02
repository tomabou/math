import NR15.Tier.StudyRadix
import NR15.Flag.OrderedRated
/-! The common lexicographic order refines a monetary objective and
separates every unordered pair of occurrence counts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Radix
open NR53 Finset Classical Incidence
open NR15.Flag.Ordered (Higher)
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ}

def sumBits (A : Finset I) (i : I) := (bits A i).toNat
def bonus (k : I → ℕ) (A : Finset I) := ∑ i ∈ A,weight k i
def factor (k : I → ℕ) := 2 * bonus k univ + 1
def key (k : I → ℕ) (w : I → ℤ) (A : Finset I) :=
  factor k * (∑ i ∈ A,w i) - bonus k A

theorem eq_code (k : I → ℕ) (A : Finset I) : bonus k A = code k (sumBits A) := by
  unfold bonus code
  conv_lhs => rw [← show univ.filter (fun i => i ∈ A) = A by ext;simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases t : i ∈ A <;> simp [sumBits,bits,t]

theorem eq_sum (k : I → ℕ) (A B : Finset I) :
    bonus k A + bonus k B = code k (sumBits A + sumBits B) := by
  simp [eq_code,code,add_mul,sum_add_distrib]

theorem eq_bits (A B : Finset I) (i) : (sumBits A + sumBits B) i ≤ 2 := by
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [sumBits,bits,a,b]

theorem mono (k : I → ℕ) (A : Finset I) : 0 ≤ bonus k A ∧ bonus k A ≤ bonus k univ :=
  ⟨sum_nonneg (fun _ _ => (pos _ _).le),
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (pos _ _).le)⟩

theorem left {k : I → ℕ} {w : I → ℤ} {A B C D : Finset I}
    (h : key k w A + key k w B ≤ key k w C + key k w D) :
    (∑ i ∈ A,w i) + (∑ i ∈ B,w i) ≤ (∑ i ∈ C,w i) + (∑ i ∈ D,w i) := by
  by_contra! l
  have q := mono k univ
  have v := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l)
    (show 0 ≤ factor k by unfold factor;omega)
  simp only [mul_add,mul_one] at v
  unfold key at h
  have f : factor k = 2*bonus k univ + 1 := rfl
  have a := mono k A
  have b := mono k B
  have c := mono k C
  have d := mono k D
  omega

theorem price (v : Function.Injective k) (w : I → ℤ) : Exterior.Price (key k w) := by
  have q (A B C D : Finset I) (m : key k w A + key k w B = key k w C + key k w D) :
      sumBits A + sumBits B = sumBits C + sumBits D := by
    have e := le_antisymm (left m.le) (left m.ge)
    have y := congrArg (fun x => factor k * x) e
    simp only [mul_add] at y
    apply recover v (eq_bits _ _) (eq_bits _ _)
    rw [← eq_sum,← eq_sum]
    unfold key at m
    omega
  refine ⟨?_,fun A B C D m => congrFun (q _ _ _ _ m),?_⟩
  · intro A B h
    have y := add_right_cancel (q A ∅ B ∅ (by rw [h]))
    ext i
    have m := congrFun y i
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [sumBits,bits,a,b] at m ⊢
  intro i A B n m
  unfold key bonus
  rw [sum_insert m,sum_insert m,sum_insert n,sum_insert n]
  ring

end NR15.Tier.Study.Radix
