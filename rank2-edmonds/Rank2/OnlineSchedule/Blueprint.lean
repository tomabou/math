import Rank2.Forest.Material
import Rank2.OnlineDelay.Execution

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Epoch OnlineDelay

variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {p t : ℕ} {f : Rates} {j : Design m n p}

structure Blueprint (f : Rates) (j : Design m n p) (c t : ℕ) where
  feedKit : UniformMM.Config
  hfeedKit : feedKit = f.feedKit
  panelKit : UniformMM.Config
  hpanelKit : panelKit = f.panelKit
  single : Bool
  hsingle : single = j.single
  limit : ℕ
  hlimit : limit = j.limit
  block : ℕ
  hblock : block = j.block
  gap : ℕ
  hgap : gap = j.gap
  step : ℕ
  hstep : step = j.step
  chips : Chips m j.block j.step j.w j.dense j.H
  hx : j.chips = some chips
  access : ∀ a (h : a ≤ j.block), Access (f.device j a h) c t
  full : ∀ (k a : ℕ) (hk : k ≤ m) (ha : a ≤ j.block+k), EC (f.full j hk ha) c t

@[macro_inline] def stretch {q : Meso.Delay.Handler m n p a}
    (s : Access q c t) (hc : c ≤ k) : Access q k t where
  center := s.center.mono hc le_rfl
  base := ⟨fun i => (s.base.slot i).mono hc le_rfl,s.base.room.trans hc⟩
  display := ⟨fun r x h => (s.display.atMask r x h).mono hc le_rfl⟩
  left I _ _ _ h e := (s.left I h e).mono hc le_rfl
  core I _ _ _ h e := (s.core I h e).mono hc le_rfl
  right I _ _ _ h e := (s.right I h e).mono hc le_rfl
  part l I J _ _ _ _ _ _ hi hj e u := (s.part l I J hi hj e u).mono hc le_rfl
  shift s' σ := (s.shift s' σ).mono hc le_rfl

@[macro_inline] def Blueprint.mono (s : Blueprint f j c t) (hc : c ≤ k) :
    Blueprint f j k t :=
  { s with
    access := fun a ha => stretch (s.access a ha) hc
    full := fun l a hl ha => (s.full l a hl ha).mono hc le_rfl }

end Rank2.OnlineSchedule

