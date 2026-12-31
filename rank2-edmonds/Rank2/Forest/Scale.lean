import Rank2.Forest.Box

/-! A single table at the fixed batch width is enough for all widths
encountered by the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open Matrix MM Code Run

variable {i j t m b d w H u L k n : ℕ}

theorem shared_bound (hb : Budget m b d L) (hk : 0 < k) (hi : i ≤ m) (hj : j ≤ b) :
    sharedW i j d k w ≤ k*w + 28*(k*L) := by
  have h₁ := matCost_le ((Nat.mul_le_mul_right d hi).trans hb.left) (hi.trans hb.large)
  have h₂ : stepW i d w + 2 ≤ w + 14*L := by
    unfold stepW
    have := hb.narrow
    have := hb.pos
    omega
  have h₃ : matCost i j (7*k+1) ≤ 12*(k*L) := by
    have ho := (Nat.mul_le_mul hi hj).trans hb.outer
    have hi' := hi.trans hb.large
    have hu := Nat.le_mul_of_pos_left L hk
    have hc := Nat.mul_le_mul_left k ho
    unfold matCost
    ring_nf at hc ⊢
    omega
  have ht := Nat.mul_le_mul_left k h₂
  unfold sharedW
  ring_nf at ht h₃ ⊢
  omega

theorem Box.contract (h : Box m b d w H) (hb : Budget m b d L) (hk : 0 < k) :
    Box m b (k*d) (k*w+52*(k*L)) (H+k) := by
  intro I J T _ _ _ hi hj ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=T) (β:=Fin k × Fin d)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact ht)
  obtain ⟨p,hp⟩ := h I J (Fin d) hi hj (by simp)
  have hv := valid_pad (Function.Embedding.refl I) (Function.Embedding.refl J) f (shared_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  have he := hb.inflate hk
  have h₁ := matCost_le ((Nat.mul_le_mul_right (k*d) hi).trans he.left) (hi.trans he.large)
  have h₂ := matCost_le ((Nat.mul_le_mul_left (k*d) hj).trans he.right) he.narrow
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans he.outer) (hi.trans he.large)
  have h₄ := shared_bound (w := w) hb hk hi hj
  exact ⟨_,hv.weaken (by omega) le_rfl⟩

/-- All axis orders. -/
structure Full (m b d w H : ℕ) : Prop where
  mbd : Box m b d w H
  bmd : Box b m d w H
  dmb : Box d m b w H
  mdb : Box m d b w H
  dbm : Box d b m w H
  bdm : Box b d m w H

theorem Full.weaken (h : Full m b d w H) (hw : w ≤ u) (hh : H ≤ L) :
    Full m b d u L :=
  ⟨h.mbd.weaken hw hh,h.bmd.weaken hw hh,h.dmb.weaken hw hh,
    h.mdb.weaken hw hh,h.dbm.weaken hw hh,h.bdm.weaken hw hh⟩

theorem Full.shrink {x y z : ℕ} (h : Full m b d w H) (hx : x ≤ m) (hy : y ≤ b)
    (hz : z ≤ d) : Full x y z w H :=
  ⟨h.mbd.shrink hx hy hz,h.bmd.shrink hy hx hz,h.dmb.shrink hz hx hy,
    h.mdb.shrink hx hz hy,h.dbm.shrink hz hy hx,h.bdm.shrink hy hz hx⟩

theorem complete (h₁ : Box m b d w H) (h₂ : Box d m b w H) (h₃ : Box d b m w H)
    (hb : Budget m b d L) : Full m b d (w+24*L) H := by
  exact ⟨h₁.weaken (by omega) le_rfl,h₁.transpose hb,
    h₂.weaken (by omega) le_rfl,h₂.transpose hb.roll,
    h₃.weaken (by omega) le_rfl,h₃.transpose hb.swap.roll⟩

theorem replicate (h₁ : Box m b d w H) (h₂ : Box d m b w H) (h₃ : Box d b m w H)
    (hb : Budget m b d L) (hk : 0 < k) :
    Full m b (k*d) (k*(w+76*L)) (H+k) := by
  rw [show k*(w+76*L) = (k*w+52*(k*L))+24*(k*L) by ring]
  exact complete (h₁.contract hb hk)
    ((h₂.stack hb hk).weaken (by omega) (by omega))
    ((h₃.stack hb.swap hk).weaken (by omega) (by omega)) (hb.inflate hk)

theorem Full.replicate (h : Full m b d w H) (hb : Budget m b d L) (hk : 0 < k) :
    Full m b (k*d) (k*(w+76*L)) (H+k) :=
  Stripe.replicate h.mbd h.dmb h.dbm hb hk

theorem Full.rotate (h : Full m b d w H) : Full d m b w H :=
  ⟨h.dmb,h.mdb,h.bdm,h.dbm,h.bmd,h.mbd⟩

theorem Full.inflate (h : Full m b d w H) (hb : Budget m b d L) (hk : 0 < k) :
    Full (k*m) (k*b) (k*d) (k*(k*(k*(w+76*L)+76*(k*L))+76*(k*(k*L)))) (H+k+k+k) :=
  (((h.replicate hb hk).rotate.replicate (hb.inflate hk).roll hk).rotate.replicate
    ((hb.inflate hk).roll.inflate hk).roll hk).rotate

end Rank2.Forest.Stripe
