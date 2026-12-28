import GMP.Charge.Degree

/-!
# One preparation at date zero

The static coordinates are built once. Their daily data are prepared
at date zero with an empty ledger, so the first daily charge has
multiplier one.
-/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

def start (F : Thick.Device W E) (n m b : ℕ) :=
  b*(m*Time.width n) + F.cost n*m + F.cost n + 1000

theorem Degree.start_le (pay : Degree sys F rate j) (sh : Budget.Shape n m k)
    (paid : u ≤ start F n m b) (extra : p ≤ r*(m*Time.width n)) :
    u+p ≤ (b+r) * (m*Time.width n) + 2*(m*budget n j) := by
  have h := pay.pays n
  have first := Nat.mul_le_mul_left m (show F.cost n ≤ budget n j by omega)
  have last := Nat.le_mul_of_pos_left (budget n j) sh.pairs
  rw [Nat.mul_comm m (F.cost n)] at first
  unfold start at paid
  rw [Nat.add_mul]
  omega

theorem coordinate_le (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1))
    (j : ℕ) : ((m*budget n j:ℕ):ℝ) ≤ 3^j * Outer.rate n m j (2*k+1) := by
  have w := Time.W_nonneg n
  have a := Time.scale_ge_one sh.vertices (by norm_num : (0:ℝ) ≤ 1/4096)
  have z := Time.scale_nonneg n (1/64)
  have fee : (m:ℝ)*Time.W n^j ≤ Outer.rate n m j (2*k+1) := by
    rw [Outer.rate_j3 sh.vertices range.1 range.2,Time.jUnit]
    refine le_add_of_nonneg_of_le (Bounds.search_nonneg _ _ _) ?_
    exact mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg _) a)
        (by positivity)) (by positivity)
  rw [Nat.cast_mul]
  calc
    _ ≤ (m:ℝ)*(3^j*Time.W n^j) :=
      mul_le_mul_of_nonneg_left (Bounds.logs sh.vertices j) (Nat.cast_nonneg _)
    _ = 3^j*((m:ℝ)*Time.W n^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fee (by positivity)

theorem Degree.initial (pay : Degree sys F rate j) (sh : Budget.Shape n m k)
    (range : Shelf.Mode.Range .third n (2*k+1))
    (sizes : Bounds.Input n m (2*k+1) (Capped.cap n k+1))
    (paid : u ≤ start F n m b) (extra : p ≤ r*(m*Time.width n))
    (opens : f ≤ Bounds.total n m (2*k+1) (Capped.cap n k+1) .upper * budget n j) :
    ((u+f+p:ℕ):ℝ) ≤ (((b+r:ℕ):ℝ) + (64*8^21+2)*3^j) * Outer.rate n m j (2*k+1) := by
  have first := (Nat.cast_le (α:=ℝ)).mpr (pay.start_le sh paid extra)
  rw [Nat.cast_add ((b+r)*(m*Time.width n)),Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat] at first
  have w := mul_le_mul_of_nonneg_left (Budget.width_rate n m j (2*k+1))
    (Nat.cast_nonneg (α:=ℝ) (b+r))
  have a := mul_le_mul_of_nonneg_left (coordinate_le sh range j) (by norm_num : (0:ℝ) ≤ 2)
  have t := (Nat.cast_le.mpr opens).trans ((threes sh range).priced sizes j)
  rw [Nat.add_right_comm,Nat.cast_add]
  exact (add_le_add (first.trans (add_le_add w a)) t).trans_eq (by ring)

end GMP.Charge
