import Rank2.OnlinePile.Cut
import Rank2.Forest.Pile

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open Circuit.Job
abbrev DeskAt (l : List (Work A m p)) := Desk A m (Channel p) Unit (count (footprint l))

def charge (c t n : ℕ) := 22000+c+6*t+n

abbrev Propose (E : Engine d m (Channel p)) (Z : Code A (Point d)) (c t n : ℕ) :=
  ∀ (l : Jobs A m p c t) (x : UniformForest.Road m), x.Fits (footprint (Jobs.view l)) →
    ∀ q : Guard (DeskAt (Jobs.view l)), Station q.spec c t →
    EC (pile E Z n (Jobs.view l) q.spec) (charge c t n) (t+1)

variable {l : List (Work A m p)} {q : DeskAt l} {x : UniformForest.Road m}

@[macro_inline] def invoke (r : Propose E Z c t n) (z : Group A m p c t)
    (h : Group.Ok l z) (e : Station q c t) :
    EC (pile E Z n l q) (charge c t n) (t+1) := by
  have hc : z.road.Fits (footprint (Jobs.view z.list)) := by rw [h.view];exact h.covered
  exact Guard.call (P:=fun q => Station q c t → EC (pile E Z n l q) (charge c t n) (t+1))
    (Eq.mp (congrArg (fun k => ∀ q : Guard (DeskAt k), Station q.spec c t →
      EC (pile E Z n k q.spec) (charge c t n) (t+1)) h.view)
      (r z.list z.road hc)) q e

@[macro_inline] def visit (r : Propose E Z c t n) (e : Station q c t)
    (hx : x.Fits (footprint l)) (z : Group A m p c t)
    {k : List (Work A m p)} (h : Group.Ok k z) (u : k ⊆ l) :
    EC (pile E Z n k (q.narrow (narrow u))) (charge c t n) (t+1) :=
  invoke r z h (e.narrow h.covered hx (narrow u))

@[macro_inline] def gather (r : Propose E Z c t n) (e : Station q c t)
    (hx : x.Fits (footprint l)) (z : EC Z c t) (f : Runner E c)
    (u v : Group A m p c t) (hu : Group.Ok (first l) u) (hv : Group.Ok (last l) v)
    (hm : 1 ≤ volume l) (hc : 5000+2*t ≤ c) :
    EC (Desk.fold E Z (footprint l) (volume l) q (tests (first l)) (tests (last l))
      (pile E Z n (first l) (q.narrow (narrow (first_sub l))))
      (pile E Z n (last l) (q.narrow (narrow (last_sub l)))))
      (charge c t n) 0 :=
  (e.fold hx z f (u.data.size+v.data.size) u.data.rules v.data.rules
    (visit r e hx u hu (first_sub l)) (visit r e hx v hv (last_sub l)) hc
    (by unfold charge;omega)
    (by rw [hu.stat.volume_eq,hv.stat.volume_eq,volumes];omega)).adjust
    (by rw [hu.stat.volume_eq,hv.stat.volume_eq,volumes,hu.stat.tests_eq,hv.stat.tests_eq])

end Rank2.OnlinePile

