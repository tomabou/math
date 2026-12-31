import Rank2.Forest.LaneGuards

/-! The trip allowance is valid for every list appended by the
current jobs. Its scale is determined by the final successful pass
through the retry procedure. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {A D : Wire} {a : A K} {b : D K} {r : Registers A s d n}
    {q : Handler m n p s.delay}

namespace Rates

def small (f : Rates) (j : Design m n p) (c h : ℕ) :=
  f.front j h + (4*c+20)+3

def tripH (f : Rates) (j : Design m n p) (c h : ℕ) :=
  f.retryP.eval (span f m + tests m + m + (fuel m + 2) +
    f.front j h + f.small j c h + c)

theorem covers (f : Rates) (m : ℕ) : 2*width m ≤ span f m ∧ tests m+1 ≤ span f m := by
  unfold span tests
  rw [add_mul]
  unfold width
  omega

theorem fuel_enough (m : ℕ) : m ≤ 2^fuel m :=
  (show m ≤ 2*m by omega).trans (fuel_le m)

end Rates

namespace Watching
open Retry Rates
variable {i : Fin m → Fin 2} {T : Assets f d m p}

theorem trip (T : Assets f d m p)
    (hw : Watching f j r q g a c u h z x L C R v l)
    (hi : Clear (Board.place C R v l.u).read (s.Y.guards i)) :
    Visit.Trip T.engine g (f.small j c h) (fuel m) (tests m) (f.tripH j c h)
      (f.costAt j) (f.prices j).bill s.Y C R v l.u x (s.guards i) r.grid (r.depot q) a z := by
  intro B y e he
  have hq := hw.depot.before (D := B) y
  have hz := hw.now.profile.alphabet
  have hZ := hw.view.grid.before (D := B) y
  have ht : c ≤ f.small j c h := by unfold small;omega
  have hx := hw.depot.center.low
  have hp : Preserve s.Y.forest Board.live (Board.place C R v l.u) (s.guards i ++ e) :=
    ((Memory.maintains hi).more _).more _
  refine setup_budget f.η f.positive f.gain T.trip f.retryP f.budget
    (f.covers m).1 (f.space p j.right) (by unfold tests;omega) (f.covers m).2
    (f.wide j) (f.pays j) (fuel_enough m) hq hz hZ.meets ht ?_ hp ?_
  · exact fun i => (hx i).trans (by unfold small;omega)
  · rw [weight_append]
    unfold tests
    have := Lane.size hw.now i
    omega

end Watching
end Rank2.Forest.Epoch
