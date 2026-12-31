import Rank2.Prime.HalfZero
import Rank2.Prime.Turn

/-! The tests needed for the first variation reduce to wedges and equality along lines. -/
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

def Wedges (W : Cells m K) := ∀ ⦃i j k⦄, Far W i j → Edge W i k → Edge W j k →
  first W i j k = 0

theorem Straight.row (hc : Straight W) (hn : Far W i j) (hm : Far W i k) (e : Edge W j k) :
    R W i j = R W i k := by
  have h := hc.ext hn hm e
  rw [gap,gap,hc.col hn hm e] at h
  linear_combination h

theorem Straight.first (hc : Straight W) (h : Standard W) (hw : Wedges W) :
    First W := by
  intro i j k hn
  by_cases e : Edge W i k
  · by_cases g : Edge W j k
    · exact hw hn e g
    have ht : Far W j k := ⟨fun e' => e (e' ▸ hn.2),not_not.mp g⟩
    rw [Rank2.Prime.first,h.noEdge ht.2,hc.col (h.sym hn) ht e]
    ring
  have ht : H W i k = 0 := not_not.mp e
  by_cases g : Edge W j k
  · have hn' : Far W i k := ⟨fun ee => g (ee ▸ h.noEdge hn.2),ht⟩
    rw [Rank2.Prime.first,hc.row hn hn' g,ht]
    ring
  rw [Rank2.Prime.first,ht,h.noEdge (not_not.mp g)]
  ring

theorem First.changed (h : First W) (f g r : Fin m → K) :
    First (turn W f g r) := by
  intro i j k hn
  rw [turn_first (show H W i j = 0 from hn.2)]
  exact h hn

theorem bridge (hw : Standard W) (e : Edge W i k) (g : Edge W j k) :
    first W i j k = 0 ↔
      (P W k i - R W i j)/H W i k = (P W k j - P W i j)/H W j k := by
  rw [first,hw.swap j k,hw.reverse e,div_eq_div_iff e g]
  constructor <;> intro h <;> linear_combination -h

theorem half_tested (h : Standard W) (hc : Straight W)
    (ht : ∀ i j k, ¬Rule.half.Bad W i j k) : Angles W ∧ First W := by
  refine ⟨?_,hc.first h ?_⟩
  · intro i j k hn e g
    by_contra h'
    exact ht i j k ⟨hn,e,g,.inl h'⟩
  intro i j k hn e g
  by_contra h'
  exact ht i j k ⟨hn,e,g,.inr h'⟩

end Rank2.Prime
