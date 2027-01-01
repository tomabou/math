import FastLDMI.Odd.Rate
import FastLDMI.ScalingDigits

/-!
# Paying all recursion levels

The number of requests need not be balanced. It is their sum
across the two children that is used here.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}

theorem area_children {l r : ℕ} (h : 8 < d) (q : Fin (p+1))
    (a : l ≤ d/2) (b : r ≤ d-d/2+1) :
    area l q.val + area r (p-q.val) ≤ area d p := by
  have x : l+1 ≤ d/2+3 := by omega
  have y : r+1 ≤ d/2+3 := by omega
  calc
    _ ≤ (l+q.val+1)*(d/2+3)+(r+(p-q.val)+1)*(d/2+3) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ x) (Nat.mul_le_mul_left _ y)
    _ ≤ (d+p+3)*(d/2+3) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ area d p := by
      have z := Nat.mul_le_mul_left (d+p+3) (show 2*(d/2+3) ≤ d+6 by omega)
      unfold area
      nlinarith

theorem smaller {j : ℕ} (b : d ≤ 2^(j+1)+4) (m : ℕ)
    (e : m ≤ d/2 ∨ m ≤ d-d/2+1) : m ≤ 2^j+4 := by
  rw [pow_succ] at b
  omega

theorem stack {q j A L R x y z : ℕ}
    (a : x ≤ q*A) (b : y ≤ q*(j+1)*L) (c : z ≤ q*(j+1)*R) (w : L+R ≤ A) :
    x+y+z ≤ q*(j+1+1)*A := by
  have s := Nat.mul_le_mul_left (q*(j+1)) w
  nlinarith

variable [DecidableEq K]

theorem solve_height {d p : ℕ} {P : Problem K d p} (h : Realizes gk ε S T D₁ C) (w : N ≤ u^4) (v : P.Valid)
    (f : d+2 ≤ N) (j : ℕ) (b : d ≤ 2^j+4) :
    P.Correct (solve gk.wide gk.menu P).value ∧
    (solve gk.wide gk.menu P).cost ≤ rate D₁ C ε N u*(j+1)*area d p := by
  by_cases t : d ≤ 8
  · rw [solve_direct _ _ _ t]
    obtain ⟨x,y⟩ := direct_spec h.schur.good v
    exact ⟨x,(Nat.add_le_add_left y checkCost).trans ((direct_le h K t f w p).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))))⟩
  · have a := (prepare_ok h.schur.good v)
    let z := (prepare gk.wide P).value
    have e : z.Valid P := a
    have c := e.left_bound v
    have r := e.right_bound v
    cases j with
    | zero => simp at b; omega
    | succ j =>
      rw [solve_split h.schur.good h.menu.good v (by omega)]
      have l : z.left.size+2 ≤ N := by omega
      have k : z.right.size+2 ≤ N := by omega
      obtain ⟨x,y⟩ := solve_height h w (e.first v) l j (smaller b _ (Or.inl c))
      obtain ⟨x',y'⟩ := solve_height h w (e.second v) k j (smaller b _ (Or.inr r))
      exact ⟨e.join v x x',stack (overhead_le h v (by omega) f w) y y'
        (area_children (by omega) z.cut c r)⟩
termination_by j

def price (D₁ C ε : ℝ) (N u d p : ℕ) :=
  rate D₁ C ε N u * (Scaling.bits d+1) * area d p

theorem solve_spec (h : Realizes gk ε S T D₁ C) (v : P.Valid) (f : d+2 ≤ N) (w : N ≤ u^4) :
    P.Correct (solve gk.wide gk.menu P).value ∧
    (solve gk.wide gk.menu P).cost ≤ price D₁ C ε N u d p :=
  solve_height h w v f (Scaling.bits d) (by have := Scaling.bits_cover d; omega)

end
end FastLDMI.Odd
