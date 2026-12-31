import Rank2.Internal.WedgeSearch

/-! Two unlabelled triangle queries for the anchored path search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j t v : Fin m} {u : Bool}
    {L : Library d m} {H : Polynomial ℕ}

def leg (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) (i t : Fin m) :=
  i ∈ side W V v u ∧ t ∈ side W V v (!u) ∧ Color W true t i

def foot (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) (t j : Fin m) :=
  j ∈ side W V v u ∧ ¬ Color W true t j

def base (W : Cells m K) (u : Bool) (i j : Fin m) :=
  if u then ¬ Color W true i j else Color W true i j

def Forked (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) (i t j : Fin m) :=
  Fork W V v u i j t

omit [DecidableEq K] in
theorem fork_iff (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) (i t j : Fin m) :
    Forked W V v u i t j ↔ targets (leg W V v u) (foot W V v u) (base W u) i t j := by
  unfold Forked Fork targets leg foot base
  tauto

def legF (P : Code D (Data d m)) (u : Bool) (i t : Fin m) :=
  both (member P u i) (both (member P (!u) t) (color P true t i))

def footF (P : Code D (Data d m)) (u : Bool) (t j : Fin m) :=
  both (member P u j) (opposite (color P true t j))

def baseF (P : Code D (Data d m)) (u : Bool) (i j : Fin m) :=
  if u then opposite (color P true i j) else color P true i j

def forkF (P : Code D (Data d m)) (o : Fin m) (L : Library d m) (u : Bool) :=
  Scout.seek o L (legF P u) (footF P u) (baseF P u)

namespace View
variable (hv : View g b h P X z V v W)
include hv

theorem leg_ok (u : Bool) :
    Scout.Rules g (legF P u) X (leg W V v u) time (peak h) :=
  fun i t => ((hv.member_ok u i).both
    ((hv.member_ok (!u) t).both (hv.color_ok true t i))).weaken
    (by unfold time; omega) (by unfold peak; omega)

theorem foot_ok (u : Bool) :
    Scout.Rules g (footF P u) X (foot W V v u) time (peak h) :=
  fun t j => ((hv.member_ok u j).both (hv.color_ok true t j).opposite).weaken
    (by unfold time; omega) (by unfold peak; omega)

theorem base_ok (u : Bool) :
    Scout.Rules g (baseF P u) X (base W u) time (peak h) := by
  intro i j
  rw [baseF,base]
  split
  · exact (hv.color_ok true i j).opposite.weaken (by unfold time; omega) (le_max_right ..)
  · exact hv.hue_ok true i j

theorem fork_ok (o : Fin m) (hl : BoolMM.Correct L w H) (u : Bool) :
    Yields g (forkF P o L u) X (Found (Forked W V v u)) (Scout.seekW m time w) (peak h) :=
  Scout.seek_ok o hl (hv.leg_ok u) (hv.foot_ok u) (hv.base_ok u) (fork_iff W V v u)

end View
end Rank2.Internal.Star.Panel
