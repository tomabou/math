import Rank2.OnlineMatrix.Strips

/-! The vertical and horizontal programs are fixed by a formula and
two lengths. The long side never enters the height allowance. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open Numbered MM Code
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Numbered I]
    {n k u w H : ℕ}

theorem tall_valid {p : Product (Fin n) J S} (hp : Valid p w H) (hn : 0 < n)
    (hnu : n ≤ u) (hi : Fintype.card I ≤ u) (hj : Fintype.card J ≤ n)
    (hs : Fintype.card S ≤ n) (hk : u ≤ k*n) (hk' : k*n ≤ 2*u) :
    let h := size_card.trans_le (hi.trans hk)
    Valid (tall p h) (k*w+120*(u*n)) H ∧ Valid (swap (tall p h)) (k*w+120*(u*n)) H := by
  dsimp only
  let f := strip (size_card.trans_le (hi.trans hk))
  have hm := valid_pad f (Function.Embedding.refl J) (Function.Embedding.refl S) (pieces_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hm
  have hq := swap_ok hm
  have hu : u ≤ u*n := Nat.le_mul_of_pos_right _ hn
  have hu' : n ≤ u*n := hnu.trans hu
  have h₀ := matCost_le (Nat.mul_le_mul hk' hs)
    (hk'.trans (Nat.le_mul_of_pos_right _ hn))
  have h₁ := matCost_le (Nat.mul_le_mul (hs.trans hnu) hj) (hs.trans hu')
  have h₂ := matCost_le (Nat.mul_le_mul hi hj) (hi.trans hu)
  have h₃ := matCost_le (Nat.mul_le_mul hi hs) (hi.trans hu)
  have h₄ := matCost_le ((Nat.mul_le_mul hj hi).trans_eq (Nat.mul_comm n u)) (hj.trans hu')
  have h₅ := Nat.le_mul_of_pos_right k hn
  rw [mul_assoc 2 u n] at h₀
  simp only [Nat.mul_add k,← Nat.mul_assoc] at hm hq
  rw [tall_eq]
  exact ⟨hm.weaken (by omega) le_rfl,hq.weaken (by omega) le_rfl⟩


theorem stripes_bounds (hn : 0 < n) (hnu : n ≤ u) :
    u ≤ stripes n u*n ∧ stripes n u*n ≤ 2*u := by
  unfold stripes
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self u n
  have h := Nat.mod_add_div u n
  rw [Nat.mul_comm n] at h
  have := Nat.mod_lt u hn
  omega

variable {B : UniformMM.Config} {C : ℕ} {e : ℝ}
    [Address J] [Address S]

theorem skinny (he : 1 ≤ e) (h : UniformMM.Solves B C 1 1 1 (e+1)) (hn : 0 < n)
    (hnu : n ≤ u) (hi : Fintype.card I ≤ u) (hj : Fintype.card J ≤ n)
    (hs : Fintype.card S ≤ n) :
    ∃ w, Valid (vertical B n u I J S) w (C*n) ∧
      Valid (horizontal B n u I J S) w (C*n) ∧
      (w:ℝ) ≤ (2*(3*C+99)+120)*u*(n:ℝ)^e := by
  have h₁ : MM.side n 1 = n := by simp [MM.side]
  obtain ⟨w,hm,hw⟩ := product_speed h hn (by linarith) (Fintype.card_fin n).le hj
    (hs.trans_eq h₁.symm) hs
  obtain ⟨ha,hb⟩ := stripes_bounds hn hnu
  have hc := tall_valid hm hn hnu hi hj hs ha hb
  unfold horizontal vertical
  rw [dite_eq_left (size_card.trans_le (hi.trans ha))]
  exact ⟨_,hc.1,hc.2,strip_bound he (by positivity) hn hb hw⟩

end Rank2.Online.Ordinal

