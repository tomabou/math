module

public import Delta.Transform

/-! Correctness of zero-padded block convolution. The same identity is
used for evaluation at a transform point and for final assembly. -/
@[expose] public section

namespace Delta
namespace Fourier
open Polynomial Finset Matrix
noncomputable section

variable {R S F I J K : Type*} [CommRing R] [CommRing S] [Field F] [Fintype J]
    {n a : ℕ}

def conv (A : Fin n → Matrix I J R) (B : Fin n → Matrix J K R) (l : Fin n) :
    Matrix I K R :=
  Matrix.of fun i k => ∑ u, ∑ v, if u.val+v.val = l.val then (A u*B v) i k else 0

def evaluate (φ : R →+* S) (z : S) (A : Fin n → Matrix I K R) :=
  Matrix.of fun i k => ∑ u, z^u.val * φ (A u i k)

theorem evaluate_conv (φ : R →+* S) (z : S) (A : Fin n → Matrix I J R)
    (B : Fin n → Matrix J K R) (h : ∀ i j : Fin n, n ≤ i.val+j.val → A i * B j = 0) :
    evaluate φ z (conv A B) = evaluate φ z A * evaluate φ z B := by
  ext i k
  simp only [evaluate,of_apply,conv,map_sum,Matrix.mul_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have hh : (∑ j, z ^ u.val * φ (A u i j) * (z ^ v.val * φ (B v j k))) =
      z^(u.val+v.val) * φ ((A u * B v) i k) := by
    rw [Matrix.mul_apply,map_sum,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul,pow_add]; ring
  rw [hh]
  by_cases hl : u.val+v.val < n
  · let l : Fin n := ⟨u.val+v.val,hl⟩
    rw [sum_eq_single l]
    · simp only [l,↓reduceIte,Matrix.mul_apply]
    · intro j _ hj
      have hn : u.val+v.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hn]
    · simp
  · rw [h u v (le_of_not_gt hl),Matrix.zero_apply,map_zero,mul_zero]
    exact sum_eq_zero fun j _ => by
      have hn : u.val+v.val ≠ j.val := fun e => hl (e.symm ▸ j.isLt)
      simp [hn]

theorem transform_map (φ : R →+* S) (z : S) (A : Fin n → Matrix I K R) (k : ℕ) :
    transform z (fun l => (A l).map φ) k = evaluate φ (z^k) A := by
  ext i j
  simp only [transform,evaluate,tr,of_apply,map_apply,pow_mul]

def blocks (n a : ℕ) (A : Matrix I K F[X]) (l : Fin n) := A.map (part a l.val)

def Short (A : Matrix I K F[X]) (n : ℕ) := ∀ i j, (A i j).natDegree < n

variable {A : Matrix I J F[X]} {B : Matrix J K F[X]}

theorem blocks_short (n : ℕ) (ha : 0 < a) (A : Matrix I K F[X]) (l : Fin n) :
    Short (blocks n a A l) a := fun _ _ => take_short ha _

omit [Fintype J] in
theorem blocks_zero (ha : Short A (a*a)) {l : Fin n} (hl : a ≤ l.val) :
    blocks n a A l = 0 := by
  ext i j k
  rw [blocks,map_apply,Matrix.zero_apply,coeff_zero]
  by_cases hk : k < a
  · rw [part_low _ _ hk]
    exact coeff_eq_zero_of_natDegree_lt ((ha i j).trans_le
      ((Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _)))
  · exact part_high _ _ (le_of_not_gt hk)

theorem no_wrap (hn : a+a ≤ n) (ha : Short A (a*a)) (hb : Short B (a*a))
    (i j : Fin n) (hij : n ≤ i.val+j.val) : blocks n a A i * blocks n a B j = 0 := by
  by_cases hi : a ≤ i.val
  · rw [blocks_zero ha hi,Matrix.zero_mul]
  rw [blocks_zero hb (by omega : a ≤ j.val),Matrix.mul_zero]

theorem conv_short (n : ℕ) (h : 0 < a) (A : Matrix I J F[X]) (B : Matrix J K F[X])
    (l : Fin n) : Short (conv (blocks n a A) (blocks n a B) l) (a+a) := by
  intro i k
  simp only [conv,of_apply]
  apply sum_short (by omega)
  intro u
  apply sum_short (by omega)
  intro v
  split
  · rw [Matrix.mul_apply]
    apply sum_short (by omega)
    intro j
    apply natDegree_mul_le.trans_lt
    exact Nat.add_lt_add (blocks_short n h A u i j) (blocks_short n h B v j k)
  · simp [h]

theorem block_value (h : 0 < a) (hn : a+a ≤ n) {A : Matrix I K F[X]}
    (ha : Short A (a*a)) : evaluate (RingHom.id _) (X^a) (blocks n a A) = A := by
  ext i k : 1
  have hl := (ha i k).trans_le (Nat.mul_le_mul_right a (show a ≤ n by omega))
  simpa only [evaluate,of_apply,blocks,map_apply,RingHom.id_apply,← pow_mul,
    Nat.mul_comm a] using (assemble h hl)

theorem assemble_conv (h : 0 < a) (hn : a+a ≤ n) (ha : Short A (a*a)) (hb : Short B (a*a))
    (i : I) (k : K) :
    (∑ l : Fin n, X^(l.val*a) * conv (blocks n a A) (blocks n a B) l i k) = (A*B) i k := by
  have he := evaluate_conv (RingHom.id _) (X^a) _ _ (no_wrap hn ha hb)
  rw [block_value h hn ha,block_value h hn hb] at he
  simpa only [evaluate,of_apply,RingHom.id_apply,← pow_mul,Nat.mul_comm a] using
    congrArg (fun M : Matrix I K F[X] => M i k) he

end
end Fourier
end Delta
