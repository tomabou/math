import Rank2.Forest.ExposureWall
import Rank2.Internal.PlainStep

/-! Full genericity implies the weaker assertion that no new
edge arises at any regular shift. This latter assertion passes
to all one-site formal motions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

open Rank2.Prime (At AM TM Ray Ext inc ind lhs mid rhs ray)
variable {U : Mid m (Ext K)}


open Internal.Pulse (lift lift_H lift_gap to_lift step Model)
variable {Z : Cells m (Ext K)}


structure Base (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  zero : Vanishes a C b (Support.all m) 0
  active : Active a b (Support.all m)

structure Still (a : Left m K) (C : Mid m K) (b : Right m K) : Prop extends Base a C b where
  quiet : Plain.Quiet a C b

structure Static (a : Left m K) (C : Mid m K) (b : Right m K) : Prop extends Base a C b where
  frozen : Frozen a C b

theorem Base.local_ (h : Base a C b) : Local a C b (Support.all m) := h.zero.local_conditions

theorem Base.silent (h : Base a C b) :
    Silent (clean (Rect.normal a C b)) (Support.all m) :=
  Rank2.Prime.silent h.local_ h.active h.zero

theorem Base.step (h : Base a C b) (hr : Ray C (pin k) U) :
    Base (lhs a C U) (mid C U) (rhs b C U) :=
  ⟨spin_vanish hr h.zero rfl,spin_active hr h.active⟩

theorem Base.hit (h : Base a C b) (i j) :
    hit a C b i j = Rect.normal a C b i j 1 0 :=
  (h.local_.framed h.active).hit C rfl rfl

theorem Base.model (h : Base a C b) (hr : Ray C (pin k) U) :
    Snapshot (clean (Rect.normal a C b)) k (Rect.normal (lhs a C U) (mid C U) (rhs b C U)) :=
  snap hr (h.local_.framed h.active) h.local_ ((h.step hr).local_.framed (h.step hr).active)

theorem Static.quiet (h : Static a C b) : Plain.Quiet a C b := by
  intro L _ f x S hr i j he
  have ha := Plain.generic_active h.local_ h.active (Support.all m)
  have hf := (Plain.silent_base h.zero (Support.all m)).local_conditions.framed ha
  apply Plain.signal_special (Plain.global _) hr
  rw [hf.hit _ rfl rfl]
  rw [h.hit] at he
  exact (h.frozen _ _ (Plain.regular_base _ _) hf _ _ he).1

theorem Static.still (h : Static a C b) : Still a C b := ⟨h.toBase,h.quiet⟩

theorem Still.spin (h : Still a C b) (hr : Ray C (pin k) U) :
    Still (lhs a C U) (mid C U) (rhs b C U) := by
  refine ⟨h.step hr,?_⟩
  intro L _ f x S hs i j he
  have hn : hit a C b i j = 0 := by
    by_contra e
    exact spin_hit hr e he
  unfold mid at hs
  rw [advance_map] at hs
  have he' := resolves_map (Pulse.sample_ray hr) f
  rw [scales_map] at he'
  have hh := he'.compose hs
  rw [←scales_add] at hh
  unfold moved lhs mid Rank2.Prime.rhs
  rw [moveL_map,advance_map,moveR_map,moveL_compose,advance_compose,moveR_compose]
  exact h.quiet (f.comp (inc K)) hh i j hn

theorem Still.absent (h : Still a C b) (hr : Ray C (pin k) U)
    (he : Rect.normal a C b i j 1 0 = 0) :
    Rect.normal (lhs a C U) (mid C U) (rhs b C U) i j 1 0 = 0 := by
  rw [←(h.step hr).hit]
  rw [←h.hit] at he
  exact h.quiet _ (Pulse.sample_ray hr) i j he

end Rank2.Expose

