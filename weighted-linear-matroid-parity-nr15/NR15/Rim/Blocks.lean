import NR15.Rim.Walk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}


def front (n u : ℕ) := univ.filter (fun i : Fin n => i.val < u)
def amount (u : ℕ) (g : Fin n → ℕ) := ∑ i ∈ front n u, g i

def count (r : Bool) (s : Guide F) (t i : ℕ) :=
  ∑ d ∈ range t, if useRow r s d i then 1 else 0

theorem paid_steps (r : Bool) (s : Guide F) (u b t : ℕ) :
    allot r s u b t = 1+t*(1+u)+(∑ i ∈ range u, count r s t i)*b := by
  unfold allot turnFee rowFee count
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,← sum_mul]
  rw [sum_comm (s:=range t) (t:=range u)]
  ring

theorem front_sum (e : u ≤ n) (v : ℕ → ℕ) :
    ∑ i ∈ range u, v i = amount (n:=n) u (fun i => v i.val) := by
  rw [amount,front,sum_filter,Fin.sum_univ_eq_sum_range
    (fun i => if i < u then v i else 0),← sum_filter]
  congr 1
  ext i
  simp only [mem_range,mem_filter]
  omega

theorem counts (m : l ≤ t) (k : ℕ) :
    (∑ d ∈ range t, if d < l ∧ k ≤ d then 1 else 0) = l-k := by
  rw [← sum_filter,show (range t).filter (fun i => i < l ∧ k ≤ i) = Ico k l by
      ext i; simp only [mem_filter,mem_range,mem_Ico];omega]
  simp

theorem count_down (q : Reads a g s.1) (m : g i ≤ t) :
    count false s t i.val = g i := by
  simpa only [count,positive q,Nat.zero_le,and_true,Nat.sub_zero] using counts m 0

theorem count_up (q : Sight p a χ g t h s) (i : Fin n) :
    count true s t i.val = g i - cut p a g i := by
  unfold count
  simp only [negative q]
  exact counts (q.scope.size _) _


end NR15.Rim
