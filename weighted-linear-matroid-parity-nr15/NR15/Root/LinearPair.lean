import NR15.Root.RouteSignals
import NR15.DP.Source

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

theorem start {V : Finset ℕ} (i : 0 ∉ V) (j : 1 ∉ V) :
    Pair V A a b {0,1} ↔ a 0*b 1-a 1*b 0 ≠ 0 := by
  have l : ({0,1} : Finset ℕ) ∩ V = ∅ := by
    ext k
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty]
    grind
  have e : ({0,1} : Finset ℕ) \ V = {0,1} := by
    ext k
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  have u (x a : Col F) : read {0,1} x a = x 0*a 0+x 1*a 1 := by simp [DP.read]
  constructor
  · intro h t
    have w (c : Col F) (p : a 0*c 1-a 1*c 0 = 0) (q : b 0*c 1-b 1*c 0 = 0) :
        c 0 = 0 ∧ c 1 = 0 := by
      have m := h.inject (fun k => if k = 0 then c 1 else -c 0)
        (by simp [l])
        (by rw [u]; simp; linear_combination p)
        (by rw [u]; simp; linear_combination q)
      exact ⟨by simpa using m 1 (by simp),by simpa using m 0 (by simp)⟩
    have v := w a (by ring) (by linear_combination -t)
    exact h.nonzero (by intro k hk; simp at hk; rcases hk with rfl|rfl; exact v.1; exact v.2)
  intro h
  refine ⟨by simp [e],?_⟩
  intro x _ p q k m
  rw [u] at p q
  suffices x k*(a 0*b 1-a 1*b 0) = 0 from (mul_eq_zero.mp this).resolve_right h
  simp at m
  rcases m with rfl|rfl
  · linear_combination b 1*p-a 1*q
  linear_combination a 0*q-b 0*p

theorem scale (n : r ≠ 0) : Pair V A a (r • b) P ↔ Pair V A a b P := by
  have e (x : Col F) : read P x (r • b) = r * read P x b := by
    simp [DP.read,mul_sum,mul_left_comm]
  constructor
  · intro h
    exact ⟨h.two,fun x t u v => h.inject _ t u (by rw [e,v,mul_zero])⟩
  intro h
  refine ⟨h.two,fun x t u v => h.inject _ t u ?_⟩
  rw [e] at v
  exact (mul_eq_zero.mp v).resolve_left n

def wedge (a b : Col F) (i : ℕ) : Col F := a i • b - b i • a

theorem pivot (ni : i ∉ P) (hi : i ∈ V)
    (m : ∀ j ∈ insert i P ∩ V, A j i = 0) (n : a i ≠ 0) :
    Pair V A a b (insert i P) ↔ Pair V A (A i) (wedge a b i) P := by
  rw [← pair_insert ni hi n (show wedge a b i i = 0 by simp [wedge,mul_comm]) m]
  rw [show wedge a b i = a i • (b - (b i / a i) • a) by
    rw [wedge,smul_sub,smul_smul,mul_div_cancel₀ _ n],scale n,pair_sub]

theorem step (ni : i ∉ P) (hi : i ∈ V)
    (m : ∀ j ∈ insert i P ∩ V, A j i = 0) :
    Pair V A a b (insert i P) ↔ Pair V A (A i) (wedge a b i) P := by
  by_cases n : a i ≠ 0
  · exact pivot ni hi m n
  by_cases w : b i ≠ 0
  · have e : wedge a b i = (-1:F) • wedge b a i := by simp [wedge]
    rw [e,scale (neg_ne_zero.mpr one_ne_zero),← pivot ni hi m w]
    exact ⟨Pair.swap,Pair.swap⟩
  push Not at n w
  constructor
  · intro h
    have e := h.inject (Pi.single i 1)
      (by intro j t; rw [read_single (mem_insert_self ..),m _ t])
      (by rw [read_single (mem_insert_self ..),n])
      (by rw [read_single (mem_insert_self ..),w])
    simpa using e i (mem_insert_self ..)
  exact fun h => False.elim (h.swap.nonzero (by simp [wedge,n,w,Vanish]))

end Net
end NR15.Root.Flag
