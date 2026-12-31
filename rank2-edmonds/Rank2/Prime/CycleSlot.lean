import Rank2.Prime.Cycle
import Rank2.Prime.TwoBinary

/-! In an induced cycle, all far entries in each column agree. -/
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
include h hw

theorem far (h' : Separate n a b) : Far W (z a) (z b) := by
  rcases h' with ⟨ha,hb,h'|h',hl,hr⟩
  · obtain ⟨hne,hn⟩ := h.apart _ _ h' hb hr
    exact ⟨hne,not_not.mp hn⟩
  obtain ⟨hne,hn⟩ := h.apart _ _ h' ha hl
  exact hw.sym ⟨hne,not_not.mp hn⟩

include hs

theorem along (r : Fin m → K) (hab : a ≤ b)
    (hd : ∀ k, a ≤ k → k ≤ b → Separate n k d) :
    slot W r (z a) (z d) = slot W r (z b) (z d) := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [ih (fun k hk h' => hd k hk (by omega))]
    have h₁ := hd b hb (by omega)
    have h₂ := hd (b+1) (by omega) le_rfl
    have he := hs.col (h.far hw h₁.sym) (h.far hw h₂.sym)
      (h.next b (lt_of_lt_of_le (by omega : b < b+1) h₂.1))
    rw [slot,slot,he]

theorem row (r : Fin m → K) (ha : Separate n a d) (hb : Separate n b d)
    (hab : a ≤ b) :
    slot W r (z a) (z d) = slot W r (z b) (z d) := by
  unfold Separate at ha hb
  by_cases hd : b+2 ≤ d ∨ d+2 ≤ a
  · exact h.along hw hs _ hab (by unfold Separate; intros;omega)
  have h₁ := h.along (d := d) hw hs r (Nat.zero_le a) (by unfold Separate;intros;omega)
  have h₂ := h.along (d := d) hw hs r (show b ≤ n by omega) (by unfold Separate;intros;omega)
  rw [←h₁,h₂,slot,slot]
  have h₃ := h.far (a := d) (b := 0) hw (by unfold Separate;omega)
  have h₄ := h.far (a := d) (b := n) hw (by unfold Separate;omega)
  rw [hs.col h₃ h₄ h.ends]

theorem columns (r : Fin m → K) : ∃ y : ℕ → K,
    ∀ ⦃i j⦄, Separate n i j → slot W r (z i) (z j) = y j := by
  have hh (j : ℕ) : ∃ y : K, ∀ i, Separate n i j → slot W r (z i) (z j) = y := by
    by_cases hj : ∃ k, Separate n k j
    · obtain ⟨k,hk⟩ := hj
      refine ⟨slot W r (z k) (z j),?_⟩
      intro i hi
      rcases le_total i k with e|e
      · exact h.row hw hs r hi hk e
      exact (h.row hw hs r hk hi e).symm
    exact ⟨0,fun i hi => (hj ⟨i,hi⟩).elim⟩
  choose y hy using hh
  exact ⟨y,fun i j => hy j i⟩

end Border

end Two

end Rank2.Prime
