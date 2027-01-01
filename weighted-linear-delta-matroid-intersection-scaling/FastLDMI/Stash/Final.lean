import FastLDMI.Stash.Path

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small


theorem allot (g : Path P C s) (h : Width s D c) (w : g.x k = stripe x) (i : V) (M : ℕ) :
    coin M D univ x i ≤ ∑ j ∈ window s i 0 k, invoice M s c j := by
  refine (debt_tail ..).trans (bill g h (paid ..) ?_ (Nat.zero_le _) le_rfl)
  rw [← unpack g _ le_rfl,w]
  rfl

theorem invoice_hi (g : Fintype.card V ≤ M^3) :
    (s j₀).scope.card * invoice M s c j₀ ≤ 6*M^3*c j₀ := by
  rw [invoice,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (5*M^3) (s j₀).scope.card
  have := (card_le_univ (s j₀).scope).trans g
  omega

theorem upper (r : Fintype.card V ≤ M^3) (g : Path P C s)
    (h : Width s D c) (w : g.x k = stripe x) :
    reserve M D univ x ≤ 6*M^3*∑ a, c a := by
  refine (sum_le_sum (s:=univ) fun i _ => allot g h w i M).trans ?_
  simp only [window,Nat.zero_le,Fin.isLt,true_and,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  simpa [← sum_filter] using invoice_hi (s:=s) (j₀:=j) (c:=c) r

omit [Fintype V] in
theorem draw (h : Ready D M a X) (w : 0 < a) (Y : List (Trace V)) (p : ℤ) :
    M^3*(heat X p - 4) + a*debt D M Y ≤ a + a*debt D M (X++Y) := by
  have d := (Demand.claim w h (Nat.mul_div_le (M^3*(heat X p-4)) a) (paid D M Y)).le
  have j := Nat.lt_div_mul_add (a:=M^3*(heat X p-4)) w
  rw [mul_comm _ a] at j
  have b := Nat.mul_le_mul_left a d
  rw [mul_add] at b
  omega


end
end FastLDMI.Stash
