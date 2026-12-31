import Rank2.OnlinePile.Register
import Rank2.OnlinePile.Launch
import Rank2.UniformForest.Fragments

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
variable {D : Depot A m (Channel p) Unit} {x : UniformForest.Road m} {V : Support m}

open Forest.Retry Circuit.Job
variable {Y : Memory m p}

/-- Uniform retry service with the two saved queues already bounded. -/
abbrev Cycles (hd : 15 ≤ d) (Y : Memory m p) (E : Engine d m (Channel p))
    (Z : Code A (Point d)) (D : Depot A m (Channel p) Unit) (n u C R : ℕ) :=
  ∀ l : Rules m p, l.length ≤ 2*u → ∀ s (V : Support m),
    FF' (Retry.loop hd Y.forest Board.live E n u Z D l (n+2) s (seed Y.nodes V))
      (Result.view (Y:=Y)) C R

@[macro_inline] def beforeLoop {hd : 15 ≤ d}
    (v : Cycles hd Y E Z D n u N r)
    (l : Rules m p) (s : ℕ) (i : Initial m p) {a : List (Work A m p)}
    (hi : Initial.Ok l u a i) :
    FF' (Retry.loop hd Y.forest Board.live E n u Z D
      (locked u l (tests a)) (n+2) s (seed Y.nodes (footprint a)))
      (Result.view (Y:=Y)) N r := by
  rw [←hi.letters,←hi.status.active]
  exact v i.old hi.width s i.data.active

@[macro_inline] def coupled {hd : 15 ≤ d} (v : Cycles hd Y E Z D n u N r)
    (f : Runner E c) (z : EC Z c t) (e : Accessor D c t) (l : Rules m p)
    (s : ℕ) (j : Jobs A m p c t) (hn : 0 < n) (hc : 5100+2*t ≤ c)
    (hN : charge c (t+2) n+2 ≤ N) :
    FF' (Retry.batch hd E Y.forest Board.live s n u Z D l (Jobs.view j))
      (Result.view (Y:=Y)) N (20008+7*t+r) := by
  let a := register l u j
  have hi := (registered l u j).1
  have ha : EC (Retry.launch E n u Z D l (Jobs.view j)) (charge c (t+2) n+2)
      ((20000+7*t)+1) := by
    refine prepay (fun _ => a) rfl (registered l u j).2 rfl ?_ (launch_cost hn _ _)
    intro i he
    have hs : Initial.Ok l u (Jobs.view j) i := by rw [he];exact hi
    exact openRun f z e l u j i.road hs.fits i.data.rules hs.status.tests_eq n hn hc
  exact (FF'.keep (ha.mono hN le_rfl) (beforeLoop v l s a.val hi)).mono le_rfl (by omega)

end Rank2.OnlinePile

