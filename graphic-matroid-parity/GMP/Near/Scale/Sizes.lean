import GMP.Near.Scale.Tiny
import GMP.Time.Bands

/-!
# The graph and the catalog fit the linear logarithmic allowance
-/

namespace GMP.Near.Scale

variable {n m ℓ k : ℕ} {s : Source k} {r : Aggregate.Axes}

theorem short (hn : 0 < n) (low : Time.scale n Time.cutoff ≤ (ℓ : ℝ))
    (high : (ℓ : ℝ) ≤ Real.sqrt n) :
    ℓ*Time.size n ℓ^140 ≤ 3^140*n := by
  have h := Time.small_overhead hn low high
  rw [add_mul,one_mul] at h
  have top : Time.scale n (4/5) ≤ n :=
    (Time.scale_mono hn (by norm_num : (4:ℝ)/5 ≤ 1)).trans_eq (Time.scale_one n)
  have main := add_le_add_iff_right _ |>.mp h
  exact_mod_cast (main.trans (mul_le_mul_of_nonneg_left top (by positivity : (0:ℝ) ≤ 3^140)))

theorem square {R c : ℕ} (hn : 0 < n) (hm : n ≤ 4*m)
    (low : Time.scale n Time.cutoff ≤ (ℓ : ℝ)) (high : (ℓ : ℝ) ≤ Real.sqrt n)
    (recnt : R+1 ≤ c*ℓ*Time.size n ℓ^41) :
    (R+1)*Time.size n ℓ^99*jump n^2 ≤ c*3^140*4*2^34 * (m*Time.width n) := by
  have hi := Nat.mul_le_mul_right (Time.size n ℓ^99) recnt
  rw [Nat.mul_assoc,← pow_add,Nat.mul_assoc] at hi
  have t : (R+1)*Time.size n ℓ^99 ≤ c*3^140*4*m := by
    refine (hi.trans (Nat.mul_le_mul_left c (short hn low high))).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_assoc (c*3^140)]
    exact Nat.mul_le_mul_left _ hm
  have small := (Nat.pow_le_pow_right (jump_pos n)
    (by decide : 2 ≤ 32)).trans (jump_le hn)
  exact (Nat.mul_le_mul t small).trans_eq (mul_mul_mul_comm ..)

structure Size (s : Source k) (r : Aggregate.Axes) (m ℓ c : ℕ) : Prop where
  positive : 0 < s.1.1
  vertices : s.1.1 ≤ 4*m
  low : Time.scale s.1.1 Time.cutoff ≤ (ℓ : ℝ)
  high : (ℓ : ℝ) ≤ Real.sqrt s.1.1
  rectangles : s.1.2.1+1 ≤ c*ℓ*Time.size s.1.1 ℓ^41
  rows : s.2.2.size ≤ c*m
  rank : r.2.1 ≤ c*m*Time.width s.1.1

def factor (c : ℕ) := 4+c+2*c+c*3^140*4*2^34

theorem Size.cost {c : ℕ} (h : Size s r m ℓ c) :
    batch s r (Time.size s.1.1 ℓ) ≤ factor c*(m*Time.width s.1.1) := by
  have recnt := square h.positive h.vertices h.low h.high h.rectangles
  have w := Time.width_pos h.positive
  have bound : s.1.1 ≤ 4*(m*Time.width s.1.1) :=
    h.vertices.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ w))
  have count := Nat.mul_le_mul h.rows (show Near.width s.1.1 ≤ 2*Time.width s.1.1
    by unfold Near.width; omega)
  rw [mul_mul_mul_comm,Nat.mul_comm c 2] at count
  have rank := h.rank
  rw [Nat.mul_assoc] at rank
  simp only [batch,rowsCost,resource,factor,Nat.add_mul] at recnt ⊢
  omega

def access (C K D F : ℕ) := C+C*(17+K+D+F+2+8)+4+3*K*(C+1)

theorem query (C K D F n : ℕ) :
    Catalog.queryPrice C K D (Near.width n) F ≤ access C K D F * Near.width n := by
  have pos : 1 ≤ Near.width n := Nat.succ_pos _
  have h := Nat.mul_le_mul_left (3*K)
    (show C*Near.width n+1 ≤ (C+1)*Near.width n by rw [Nat.succ_mul]; omega)
  rw [← Nat.mul_assoc] at h
  simp only [Catalog.queryPrice,access,Nat.add_mul,Nat.mul_right_comm C (Near.width n)]
  omega

end GMP.Near.Scale
