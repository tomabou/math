import Rank2.Forest.Shared

/-! Tables of available matrix products for fixed axes. Small axes
include the empty type. All three orientations are provided explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open Matrix MM Code Run

variable {i j t m b d w H u L k n : ℕ}

/-- A single orientation. -/
def Box (i j t w H : ℕ) :=
  ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T],
    Fintype.card I ≤ i → Fintype.card J ≤ j → Fintype.card T ≤ t →
      ∃ p : Product I J T, Valid p w H

theorem Box.weaken (h : Box i j t w H) (hw : w ≤ u) (hh : H ≤ L) :
    Box i j t u L := by
  intro I J T _ _ _ hi hj ht
  obtain ⟨p,hp⟩ := h I J T hi hj ht
  exact ⟨p,hp.weaken hw hh⟩

theorem Box.shrink {x y z : ℕ} (h : Box i j t w H) (hi : x ≤ i) (hj : y ≤ j)
    (ht : z ≤ t) : Box x y z w H := by
  intro I J T _ _ _ hx hy hz
  exact h I J T (hx.trans hi) (hy.trans hj) (hz.trans ht)

structure Budget (m b d L : ℕ) : Prop where
  pos : 0 < L
  large : m ≤ L
  middle : b ≤ L
  narrow : d ≤ L
  outer : m*b ≤ L
  left  : m*d ≤ L
  right : d*b ≤ L

theorem Budget.swap (h : Budget m b d L) : Budget b m d L :=
  ⟨h.pos,h.middle,h.large,h.narrow,(Nat.mul_comm ..).le.trans h.outer,
    (Nat.mul_comm ..).le.trans h.right,(Nat.mul_comm ..).le.trans h.left⟩

theorem Budget.roll (h : Budget m b d L) : Budget d m b L :=
  ⟨h.pos,h.narrow,h.large,h.middle,(Nat.mul_comm ..).le.trans h.left,h.right,
    (Nat.mul_comm ..).le.trans h.outer⟩

theorem Budget.of_sizes (hd : 0 < d) (hb : d ≤ b) (hm : b ≤ m) :
    Budget m b d (m*b) := by
  have h : 0 < b := hd.trans_le hb
  have he := Nat.le_mul_of_pos_right m h
  exact ⟨h.trans_le (hm.trans he),he,hm.trans he,hb.trans (hm.trans he),le_rfl,
    Nat.mul_le_mul_left _ hb,Nat.mul_le_mul_right _ (hb.trans hm)⟩

theorem Budget.inflate (h : Budget m b d L) (hk : 0 < k) : Budget m b (k*d) (k*L) := by
  have he := Nat.le_mul_of_pos_left L hk
  refine ⟨Nat.mul_pos hk h.pos,h.large.trans he,h.middle.trans he,
    Nat.mul_le_mul_left _ h.narrow,h.outer.trans he,?_,?_⟩
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ h.left
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h.right

theorem Box.transpose (h : Box m b d w H) (hb : Budget m b d L) :
    Box b m d (w+24*L) H := by
  intro J I T _ _ _ hj hi ht
  obtain ⟨p,hp⟩ := h I J T hi hj ht
  have h₁ := matCost_le ((Nat.mul_le_mul hi ht).trans hb.left) (hi.trans hb.large)
  have h₂ := matCost_le ((Nat.mul_le_mul ht hj).trans hb.right) (ht.trans hb.narrow)
  have h₃ := matCost_le ((Nat.mul_le_mul hj hi).trans hb.swap.outer) (hj.trans hb.middle)
  exact ⟨_,(swap_ok hp).weaken (by omega) le_rfl⟩

/-- Vertically tiled products. -/
theorem Box.stack (h : Box d m b w H) (hb : Budget m b d L) (hk : 0 < k) :
    Box (k*d) m b (k*w+40*(k*L)) H := by
  intro I J T _ _ _ hi hj ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=I) (β:=Fin k × Fin d)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact hi)
  obtain ⟨p,hp⟩ := h (Fin d) J T (by simp) hj ht
  have hv := valid_pad f (Function.Embedding.refl J) (Function.Embedding.refl T) (pieces_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  have he := (hb.inflate hk).roll
  have h₁ := matCost_le ((Nat.mul_le_mul_left (k*d) ht).trans he.left) he.large
  have h₂ := matCost_le ((Nat.mul_le_mul ht hj).trans he.right) (ht.trans he.narrow)
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans he.outer) (hi.trans he.large)
  have hr := Nat.le_mul_of_pos_right k hb.pos
  have hd := he.large
  simp only [Nat.mul_add k,← Nat.mul_assoc] at hv
  exact ⟨_,hv.weaken (by omega) le_rfl⟩

end Rank2.Forest.Stripe
