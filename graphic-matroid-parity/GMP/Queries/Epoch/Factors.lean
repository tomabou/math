import GMP.Queries.Epoch.Quote

/-!
# The two independent scan frequencies
-/

namespace GMP.Queries.Epoch

open Stack

variable {q : Quote} {l : Layout} {p : Ledger} {B T : ℕ}

theorem Nested.fan {a w u : ℕ} (h : Nested a w u) : 0 < a :=
  Nat.pos_of_ne_zero (by
    intro e
    have r := h.ratio
    have f := h.parent
    rw [e,Nat.zero_mul] at r
    omega)

theorem Fits.positive (v : Fits q l p B T) : 0 < B :=
  (Nat.mul_pos (v.nested.parent.trans_le v.horizon) (Nat.succ_pos _)).trans_le v.now

theorem Fits.storage (v : Fits q l p B T) (y : ℕ) :
    l.E.M ≤ B ∧ l.E.N*l.E.F ≤ B ∧
    initial l.E q.a (q.pay l.E.h) (B*y) (q.rate l.E.h) ≤
      B*q.storage l.E.h y := by
  have h := v.room
  have i : l.E.M ≤ B := by unfold Bridge.Config.capacity at h; omega
  have t := (Nat.le_of_dvd v.nested.parent v.nested.divides).trans v.horizon
  have j := (Anchor.scaled (Nat.div_pos t v.nested.child) _).trans v.copies
  have pos := v.positive
  refine ⟨i,j,?_⟩
  have x := Nat.mul_le_mul_right (q.rate l.E.h+3)
    (show l.E.M+1 ≤ B*2 by omega)
  have z := Nat.mul_le_mul_left q.a (show 22+17*l.E.M+11*(l.E.N*l.E.F) ≤ B*(22+17+11)
    by omega)
  have a := Anchor.scaled pos (q.pay l.E.h)
  unfold initial Bridge.prepCost Quote.storage
  rw [Nat.mul_assoc B 2] at x
  rw [Nat.mul_left_comm q.a B] at z
  simp only [Nat.mul_add] at x z ⊢
  omega

theorem daily_le (q : Quote) (l : Layout) (y : ℕ) :
    (q.design l y).day ≤ (l.now+1)*q.daily l.E.h := by
  let c := q.pay l.E.h
  have z := Anchor.scaled (Nat.succ_pos l.now) c
  have t := Nat.mul_le_mul_right (Anchor.cutPrice l.E.h+4) (Nat.le_succ l.now)
  change (l.now+1)*c+2+l.now*(Anchor.cutPrice l.E.h+4)+c+3 ≤
    (l.now+1)*(c+2+(Anchor.cutPrice l.E.h+4)+c+3)
  simp only [Nat.mul_add,Nat.succ_eq_add_one] at z t ⊢
  omega

theorem periodic_le (q : Quote) (l : Layout) (y : ℕ) :
    (q.design l y).event ≤ (l.old+1)*q.periodic l.E.h y := by
  let c := q.pay l.E.h
  have z := Anchor.scaled (Nat.succ_pos l.old) c
  have r := Anchor.scaled (Nat.succ_pos l.old) (q.wake l.E.h y)
  change (l.old+1)*c+2+(l.old+1)*Ordered.cost l.E.h 6+4+q.wake l.E.h y+1+c+5 ≤
    (l.old+1)*(c+2+Ordered.cost l.E.h 6+4+q.wake l.E.h y+1+c+5)
  simp only [Nat.mul_add,Nat.succ_eq_add_one] at z r ⊢
  omega

end GMP.Queries.Epoch
