import Rank2.OnlineMatrix.Valid
import Rank2.OnlineMatrix.Product
import Rank2.OnlineMatrix.Gauss

/-! General requirements on the two interpreters. The parameter passed
to a compiler is a scale, not a precomputed list of labels. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open UniformMM
variable {t v n k w i j l C : ℕ} {x s a b c D : ℝ} {B : Config}

theorem area_bound (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (hl : l ≤ n) :
    area i j l ≤ 11*(n*n) := by
  have h := Nat.mul_le_mul hi hl
  have g := Nat.mul_le_mul hl hj
  have f := Nat.mul_le_mul hi hj
  have := Nat.le_mul_of_pos_right n hn
  unfold area rect
  omega

theorem two_bound (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    two i j ≤ 11*(n*n) := by
  have h := Nat.mul_le_mul hi hj
  have g := Nat.mul_le_mul hj hi
  have := Nat.le_mul_of_pos_right n hn
  unfold two rect
  omega

theorem charge_le (hn : 0 < n) (hs : 2 ≤ s)
    (ha : k ≤ 11*(n*n)) (hw : ((t+w:ℕ):ℝ) ≤ D*(n:ℝ)^s) :
    ((charge t k+w:ℕ):ℝ) ≤ (3*D+99)*(n:ℝ)^s := by
  have h := Elim.square_le hn hs
  have he : (k:ℝ) ≤ 11*((n:ℝ)*n) := by exact_mod_cast ha
  unfold charge
  push_cast at hw ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) w]

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T]

theorem product_bound (h : UniformMM.Solves B C a b c s) (hn : 0 < n)
    (hi : Fintype.card I ≤ MM.side n a) (hj : Fintype.card J ≤ MM.side n b)
    (hk : Fintype.card T ≤ MM.side n c) :
    ∃ w, MM.Valid (product B n I J T) w (C*n) ∧
      (w:ℝ) ≤ 3*((C:ℝ)*(n:ℝ)^s)+9*area (Fintype.card I) (Fintype.card J) (Fintype.card T) := by
  let u := Names.fixed I
  let v := Names.fixed J
  let z := Names.fixed T
  obtain ⟨w,hm,hw⟩ := h n hn u.n v.n z.n (u.count.trans_le hi)
    (v.count.trans_le hj) (z.count.trans_le hk)
  refine ⟨_,product_valid u v z hm,?_⟩
  rw [← u.count,← v.count,← z.count]
  simp only [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hw ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) w]

theorem product_speed (h : UniformMM.Solves B C 1 1 c s) (hn : 0 < n) (hs : 2 ≤ s)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    (hk : Fintype.card T ≤ MM.side n c) (ht : Fintype.card T ≤ n) :
    ∃ w, MM.Valid (product B n I J T) w (C*n) ∧ (w:ℝ) ≤ (3*C+99)*(n:ℝ)^s := by
  let u := Names.fixed I
  let v := Names.fixed J
  let z := Names.fixed T
  have h₁ : MM.side n 1 = n := by simp [MM.side]
  obtain ⟨w,hm,hw⟩ := h n hn u.n v.n z.n (by rw [u.count,h₁];exact hi)
    (by rw [v.count,h₁];exact hj) (z.count.trans_le hk)
  exact ⟨_,product_valid u v z hm,charge_le hn hs
    (area_bound hn (u.count.trans_le hi) (v.count.trans_le hj) (z.count.trans_le ht)) hw⟩

theorem inverse_speed (h : UniformElim.Solves B C D s) (hn : 0 < n) (hs : 2 ≤ s)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    ∃ w, Elim.Gauss (inverse B n I J) w (4*n) (C*(4*n)) ∧
      (w:ℝ) ≤ (3*D+99)*(n:ℝ)^s := by
  let u := Names.fixed I
  let v := Names.fixed J
  obtain ⟨w,hm,hw⟩ := h n hn u.n v.n (u.count.trans_le hi) (v.count.trans_le hj)
  exact ⟨_,solve_valid u v hm,charge_le hn hs
    (two_bound hn (u.count.trans_le hi) (v.count.trans_le hj)) hw⟩

end Rank2.Online.Ordinal

