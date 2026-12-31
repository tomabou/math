import Rank2.Prime.HalfShadow
import Rank2.Prime.HalfMagnitude

/-! A fixed nonneighbor per column and neighbor per row remove all continuous row and column choices. -/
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

structure Anchors (W : Cells m K) (p q : Fin m → Fin m) : Prop where
  off : ∀ i, Far W i (p i)
  on : ∀ i, Edge W i (q i)

def reduced (W : Cells m K) (p q : Fin m → Fin m) : Cells m K :=
  turn W (eraseOff W p) 0 (bendOff W p q)

structure Reduced (W : Cells m K) (p q : Fin m → Fin m) : Prop extends Anchors W p q where
  col : ∀ i, P W (p i) i = 0
  row : ∀ i, P W i (q i) = 0

theorem Anchors.reduced (h : Anchors W p q) (hw : Standard W) :
    Reduced (Rank2.Prime.reduced W p q) p q := by
  refine ⟨⟨h.off,h.on⟩,?_,?_⟩
  · intro i
    rw [Rank2.Prime.reduced,turn_P,eraseOff]
    have hh : H W (p i) i = 0 := by
      exact hw.noEdge (h.off i).2
    rw [hh,zero_mul,sub_zero,add_neg_cancel]
  · intro i
    rw [Rank2.Prime.reduced,turn_P,eraseOff,bendOff,mul_div_cancel₀ _ (h.on i),←sub_eq_add_neg,
      sub_self]

theorem Straight.changed (hs : Straight W) (hw : Standard W) (f g r : Fin m → K) :
    Straight (turn W f g r) := by
  refine ⟨?_,?_⟩
  · intro i j k hn hm e
    rw [hw.turn_gap]
    exact hs.ext hn hm e
  intro i j k hn hm e
  have h₁ : H W i j = 0 := hn.2
  have h₂ : H W i k = 0 := hm.2
  rw [turn_P,turn_P,hs.col hn hm e,hw.noEdge h₁,hw.noEdge h₂,zero_mul,zero_mul]

theorem Angles.changed (hs : Angles W) (hw : Standard W) (f g r : Fin m → K) :
    Angles (turn W f g r) := by
  intro i j k hn e h
  rw [angle,hw.turn_gap,turn_H,turn_H]
  exact hs hn e h

theorem HalfMagnitude.changed (hs : HalfMagnitude W u) (hw : Standard W)
    (f g r : Fin m → K) : HalfMagnitude (turn W f g r) u := by
  refine ⟨hs.site,?_,hs.on⟩
  intro i j hn
  rw [hw.turn_positive,hw.turn_gap]
  exact hs.off hn

theorem Full.changed (hs : Full W) (hw : Standard W) (f g r : Fin m → K) :
    Full (turn W f g r) := by
  intro i j hn
  rw [hw.turn_gap]; exact hs hn

theorem Magnitude.changed {c : K} (hs : Magnitude W u c) (hw : Standard W)
    (f g r : Fin m → K) : Magnitude (turn W f g r) u c := by
  refine ⟨hs.site,hs.common,?_,hs.on⟩
  intro i j hn
  rw [hw.turn_gap]; exact hs.off hn

def Binary (W : Cells m K) (r : Fin m → K) :=
  ∀ ⦃i j⦄, i ≠ j → P W i j = 0 ∨ P W i j = r j

end Rank2.Prime
