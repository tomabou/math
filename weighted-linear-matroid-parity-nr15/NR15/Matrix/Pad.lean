import NR15.Matrix.Runtime
import NR53.Strip

/-!
Rectangular multiplication with three independent block lengths.
We compute the depth by the old size scans, and each input is copied
on just its logical rectangle. Out of bounds array values play no role.
-/
set_option autoImplicit false
namespace NR15.Rect
open NR53 Finset Real
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F] {q : ℕ}
  {s : ℝ} {u n m : I → ℕ} {T : I → ℝ} {input : I → X} {M : I → Grid F}

theorem pay_sizes (hu : Paid F input u T) (pos : ∀ i, 0 < u i)
    (cap : ∀ i, (u i:ℝ) ≤ T i) (hq : 2 ≤ q) (h : ℕ) :
    Paid F input (fun i => sizesFor q h (u i)) T := by
  obtain ⟨C,c⟩ := size_code F hq h
  refine hu.seq (c.paid u (C*2) ?_)
  intro i
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : (1:ℝ) ≤ u i := by exact_mod_cast pos i
  linarith [cap i]

theorem pay_copy (hn : Paid F input n T) (hm : Paid F input m T) (ha : Paid F input M T)
    (budget : Budget T) (cost : ∀ i, (n i:ℝ) ≤ T i ∧ (m i:ℝ) ≤ T i ∧
      (n i:ℝ)*m i ≤ T i) :
    Paid F input (fun i => rectangle (n i) (m i) (M i)) T := by
  let J := ℕ × ℕ × Grid F
  have x := Fixed.var (F := F) (X := J)
  have y := Fixed.var (F := F) (X := (J × ℕ) × ℕ)
  exact (hn.pair (hm.pair ha)).seq (Fixed.payRect x.fst x.snd.fst
    ((y.fst.fst.snd.snd.get y.fst.snd).get y.snd) _ budget cost)

theorem pay_box {a b : ℕ} (hn : Paid F input n T) (hm : Paid F input m T)
    (ha : Paid F input M T) (pos : ∀ i, 0 < u i) (cap : ∀ i, ((u i:ℝ)^s) ≤ T i)
    (cost : (a:ℝ)+b ≤ s) (an : ∀ i, n i ≤ u i^a) (bm : ∀ i, m i ≤ u i^b) :
    Paid F input (fun i => rectangle (n i) (m i) (M i)) T := by
  have hp := Budget.of_nat pos
  have hs : 0 ≤ s := le_trans (by positivity) cost
  apply pay_copy hn hm ha ((hp.pow hs).grow cap)
  intro i
  have h := pos i
  apply box_le (by positivity) (by positivity) (an i) (bm i)
  apply le_trans _ (cap i)
  rw [← Nat.cast_mul, ← pow_add, Nat.cast_pow, ← rpow_natCast, Nat.cast_add]
  exact rpow_le_rpow_of_exponent_le (hp i) cost

omit [DecidableEq F] in
theorem padded_dot (X Y : Grid F) (n b m l i j : ℕ) (hi : i < n) (hj : j < m) (hb : b ≤ l) :
    dot (rectangle n b X) (rectangle b m Y) l i j = dot X Y b i j := by
  unfold dot
  rw [Fin.sum_univ_eq_sum_range (fun k => rectangle n b X i k * rectangle b m Y k j),
      Fin.sum_univ_eq_sum_range (fun k => X i k * Y k j)]
  calc
    _ = ∑ k ∈ range b, rectangle n b X i k * rectangle b m Y k j := by
      symm
      apply sum_subset (range_mono hb)
      intro a _ h
      have le : b ≤ a := Nat.le_of_not_lt (fun ha => h (mem_range.mpr ha))
      simp [rectangle,hi,le]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [rectangle_in _ hi (mem_range.mp hk),rectangle_in _ (mem_range.mp hk) hj]

theorem pad_le {u n a : ℕ} (hq : 2 ≤ q) (hn : n ≤ u^a) : n ≤ (q^a)^Nat.clog q u := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact hn.trans (Nat.pow_le_pow_left (Nat.le_pow_clog hq u) _)

theorem scale_bound {a b : ℕ} (hq : 2 ≤ q) (ab : (a:ℝ) + b ≤ s) :
    (((q^a)*(q^b):ℕ):ℝ) ≤ (q:ℝ)^s := by
  rw [← pow_add,Nat.cast_pow,← rpow_natCast,Nat.cast_add]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q by omega)) ab

end NR15.Rect
