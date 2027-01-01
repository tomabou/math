module

public import Delta.Convolution

/-! The base case of the recursion multiplies coefficient matrices and
sums the corresponding antidiagonals. -/
@[expose] public section

namespace Delta
namespace Fourier
open Polynomial Finset Matrix View
noncomputable section

variable {W F : Type*} [Field F] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {Γ : View W F} {r : Rate} {b c n m : ℕ}

def MulAt (W F : Type*) [Field F] (r : Rate) (b n c : ℕ) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {Γ : View W F}
    {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]},
    Fintype.card I ≤ b → Fintype.card J ≤ b → Fintype.card K ≤ b →
    Γ.HasP A → Γ.HasP B → (∀ w, Γ.live w → Short (A w) n) → (∀ w, Γ.live w → Short (B w) n) →
    BuildP r Γ c fun w => A w * B w

variable {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]}

omit [Fintype I] [Fintype K] in
theorem Short.mul {A : Matrix I J F[X]} {B : Matrix J K F[X]}
    (ha : Short A n) (hb : Short B m) (h : 0 < n) : Short (A*B) (n+m) := by
  intro i k
  rw [Matrix.mul_apply]
  apply sum_short (by omega)
  exact fun j => natDegree_mul_le.trans_lt (Nat.add_lt_add (ha i j) (hb j k))

def coeffMat (A : Matrix I J F[X]) (k : ℕ) := A.map (fun a => a.coeff k)

omit [Fintype I] [Fintype K] in
theorem coeff_total (A : Matrix I J F[X]) (B : Matrix J K F[X]) (k : ℕ) (i : I) (j : K) :
    (∑ l : Fin (k+1), (coeffMat A l * coeffMat B (k-l.val)) i j) =
      ((A*B) i j).coeff k := by
  simp only [coeffMat,Matrix.mul_apply,map_apply,finsetSum_coeff,coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun l => (A i u).coeff l * (B u j).coeff (k-l))]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (A i u).coeff a * (B u j).coeff b) k).symm

theorem coeff_product (hp : 0 < b) (hl : b ≤ r.limit)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b)
    (ha : Γ.HasP A) (hb : Γ.HasP B) {k : ℕ} (h : k < n) :
    BuildMat r Γ (2*n*(r.price*b*b)) fun w => coeffMat (A w * B w) k := by
  let M := fun (l : Fin (k+1)) (w : W) => coeffMat (A w) l * coeffMat (B w) (k-l.val)
  have u := Plan.uniform (P := fun l Δ => Δ.Mat (M l))
    (fun _ _ _ d v => v.mono d) (fun l => squareMul
      (A := fun w => coeffMat (A w) l) (B := fun w => coeffMat (B w) (k-l.val))
      (fun i j => ha i j _) (fun i j => hb i j _) hp hl hi hj hk)
  rw [Fintype.card_fin] at u
  have cost : (k+1)*(r.price*b*b) + Fintype.card I*Fintype.card K*(k+1) ≤
      2*n*(r.price*b*b) := by
    have hh := Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left b r.pos)) hk
    have h₁ := Nat.mul_le_mul_right (r.price*b*b) h
    have h₂ := Nat.mul_le_mul_right (k+1) hh
    linarith only [show (k+1)*(r.price*b*b) ≤ n*(r.price*b*b) from h₁,h₂]
  refine Plan.weaken (u.bind ?_) cost
  intro Δ d z
  apply matrix
  intro i j
  have hv := Build.total (f := fun l w => M l w i j) (n := 0) (r := r) fun l => (z l i j).build
  rw [Fintype.card_fin,Nat.zero_add,Nat.mul_one] at hv
  exact hv.congr fun w _ => coeff_total (A w) (B w) k i j

omit [Fintype I] [Fintype J] in
theorem tabulate (bound : ∀ w, Γ.live w → Short (A w) n)
    (get : ∀ k, k < n → BuildMat r Γ c fun w => coeffMat (A w) k) :
    BuildP r Γ (n*c) A := by
  have v := Plan.uniform (P := fun k : Fin n => fun Δ => Δ.Mat (fun w => coeffMat (A w) k.val))
    (fun _ _ _ d hh => hh.mono d) (fun k => get _ k.isLt)
  rw [Fintype.card_fin] at v
  refine v.post ?_
  intro Δ d h i j k
  by_cases hk : k < n
  · exact h ⟨k,hk⟩ i j
  · exact Δ.zero.congr fun w hw =>
      (coeff_eq_zero_of_natDegree_lt ((bound w (d.1 w hw) i j).trans_le (le_of_not_gt hk))).symm

theorem base (hp : 0 < b) (hl : b ≤ r.limit) (hn : 0 < n) :
    MulAt W F r b n (8*n*n*(r.price*b*b)) := by
  intro I J K _ _ _ Γ A B hi hj hk ha hb ma mb
  rw [show 8*n*n*(r.price*b*b) = (n+n)*(2*(n+n)*(r.price*b*b)) by ring]
  exact tabulate (fun w hw => (ma w hw).mul (mb w hw) hn)
    (fun _ h => coeff_product hp hl hi hj hk ha hb h)

end
end Fourier
end Delta
