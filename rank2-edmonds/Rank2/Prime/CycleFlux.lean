import Rank2.Prime.CycleSlot

/-! The edge differences telescope around every induced cycle of length at least four. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}
variable {c : K}

namespace Two
open scoped Classical
variable {z : ℕ → Fin m} {n a b d : ℕ}
namespace Border
variable (h : Border (Edge W) z n) (hw : Standard W) (hs : Straight W)


def flux (W : Cells m K) (r : Fin m → K) (z : ℕ → Fin m) (y : ℕ → K)
    (i j : ℕ) := y i + y j - slot W r (z i) (z j)

variable (ht : (2:K) = 0) (hm : Magnitude W r c) (hf : ∀ ⦃i j k⦄, i ≤ n → j ≤ n → k ≤ n →
    Far W (z i) (z j) → Edge W (z i) (z k) → Edge W (z j) (z k) →
      first W (z i) (z j) (z k) = 0)
include h hw ht hm hf

theorem convert {y : ℕ → K} (hy : ∀ ⦃i j⦄, Separate n i j → slot W r (z i) (z j) = y j)
    (e : Edge W (z a) (z b)) (g : Edge W (z b) (z d)) (hb : b ≤ n) (hd : Separate n a d) :
    weight W r (z a) (z b) = flux W r z y a b - flux W r z y b d := by
  have hn := h.far hw hd
  have hp := (wedge ht hm hw e (hw.back g) hn).mp (hf hd.1 hd.2.1 hb hn e (hw.back g))
  rw [hy hd,hy hd.sym] at hp
  unfold flux weight
  linear_combination hp + ht

include hs

theorem balance (he : ∀ i, 0 < i → i < n →
    t (z i) - t (z (i+1)) = weight W r (z i) (z (i+1))) :
    weight W r (z 0) (z 1) + t (z 1) = weight W r (z 0) (z n) + t (z n) := by
  have hn := h.large
  obtain ⟨y,hy⟩ := h.columns hw hs r
  let f := flux W r z y
  have top : weight W r (z 0) (z 1) = f 0 1 - f 1 2 :=
    h.convert hw ht hm hf hy (h.next 0 (by omega)) (h.next 1 (by omega))
      (by omega) (by unfold Separate;omega)
  have bot : weight W r (z n) (z 0) = f n 0 - f 0 1 :=
    h.convert hw ht hm hf hy (hw.back h.ends) (h.next 0 (by omega))
      (by omega) (by unfold Separate;omega)
  have h₁ (i : ℕ) (hi : 1 ≤ i) (hj : i < n) :
      t (z 1) - t (z i) = f 1 2 - f i (i+1) := by
    induction i,hi using Nat.le_induction with
    | base => rw [sub_self,sub_self]
    | succ i hi ih =>
      have hh := he i hi (by omega)
      rw [h.convert hw ht hm hf hy (h.next i (by omega)) (h.next (i+1) hj)
        (by omega) (by unfold Separate; omega)] at hh
      specialize ih (by omega)
      dsimp [f] at *
      linear_combination ih + hh
  have h₂ : t (z (n-1)) - t (z n) = f (n-1) n - f n 0 := by
    have hh := he (n-1) (by omega) (by omega)
    have hh' := h.next (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh hh'
    exact hh.trans (h.convert hw ht hm hf hy hh' (hw.back h.ends)
      (by omega) (by unfold Separate;omega))
  have h₃ := h₁ (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h₃
  have h₄ : weight W r (z 0) (z n) + weight W r (z n) (z 0) = 0 := by
    unfold weight
    linear_combination ht
  linear_combination top + bot + h₂ + h₃ - h₄

end Border

end Two

end Rank2.Prime
