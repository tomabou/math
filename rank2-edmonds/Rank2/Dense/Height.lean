import Rank2.Dense.Prepare
import Rank2.Assembly.Compose

/-! The signed rational lengths in all original dense tables pay for
the total length of their width-two replacement under a quadratic bound.
An empty side needs no scalar arithmetic in the subsequent solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

open Polynomial
variable {a : Buffers n p m ℚ} {x : Data n p m ℚ}

def length (a : Buffers n p m ℚ) := 1 + ∑ k, Rank2.entries (Matrix.of (a k))

theorem low (a : Buffers n p m ℚ) : Low rational (length a) a := by
  intro k
  apply (entries_small _).mono
  exact (Finset.single_le_sum (f := fun i => Rank2.entries (Matrix.of (a i)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (Nat.le_add_left ..)

theorem volume (a : Buffers n p m ℚ) : (m+1)*n*p ≤ length a := by
  calc
    _ = ∑ _ : Fin (m+1), n*p := by simp [Nat.mul_assoc]
    _ ≤ ∑ k, Rank2.entries (Matrix.of (a k)) :=
      Finset.sum_le_sum fun k _ => by simpa using entries_card (Matrix.of (a k))
    _ ≤ length a := Nat.le_add_left ..

private theorem entry_bound {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℚ}
    (ha : Small rational b A) : Rank2.entries A ≤ Fintype.card I * (Fintype.card J * b) := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : J, b :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha i j
    _ = _ := by simp

private theorem slots (hn : 0 < n) (hp : 0 < p) (a : Buffers n p m ℚ) :
    n*p + n*(m*2) + (m*2)*p ≤ 5*length a := by
  have hv := volume a
  have hs : m*n*p ≤ length a := (Nat.mul_le_mul_right p
    (Nat.mul_le_mul_right n (Nat.le_succ m))).trans hv
  have h₁ : n*p ≤ length a := (Nat.mul_le_mul_right p
    (Nat.le_mul_of_pos_left n (Nat.succ_pos m))).trans hv
  have h₂ : n*m ≤ length a := by
    rw [Nat.mul_comm]
    exact (Nat.le_mul_of_pos_right _ hp).trans hs
  have h₃ : m*p ≤ length a :=
    (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right m hn)).trans hs
  rw [← Nat.mul_assoc n m 2,Nat.mul_right_comm m 2 p]
  omega

theorem input_bound (hn : 0 < n) (hp : 0 < p)
    (hx : Pencil.InputBound rational (ceiling (length a)) x) :
    inputLength x ≤ 1+5*length a*ceiling (length a) := by
  have h := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (entry_bound hx.1) 1) (entry_bound hx.2.1))
    (entry_bound hx.2.2)
  simp only [line_size,Fintype.card_fin] at h
  refine h.trans ?_
  calc
    _ = 1 + (n*p+n*(m*2)+(m*2)*p)*ceiling (length a) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (slots hn hp a)) _

def guard (P : ℕ[X]) (n p : ℕ) : ℕ[X] := if n = 0 ∨ p = 0 then 0 else P

def wrap (P : ℕ[X]) : ℕ[X] :=
  let H : ℕ[X] := 8*X+36
  H + P.comp (1+5*X*H)

theorem peak_bound (P : ℕ[X]) (hx : Pencil.InputBound rational (ceiling (length a)) x) :
    max (ceiling (length a)) ((guard P n p).eval (inputLength x)) ≤
      (wrap P).eval (length a) := by
  have e (t : ℕ) : (wrap P).eval t = ceiling t + P.eval (1+5*t*ceiling t) := by
    simp [wrap,Polynomial.eval_comp,ceiling]
  rw [e]
  apply max_le (Nat.le_add_right ..)
  unfold guard
  split
  · simp
  · exact (eval_mono P (input_bound (by omega) (by omega) hx)).trans (Nat.le_add_left ..)

end Rank2.Audit.Dense
