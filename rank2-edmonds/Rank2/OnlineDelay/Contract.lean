import Rank2.Meso.Panels
import Rank2.Meso.DelayedSpeed
import Rank2.OnlineRect.Service

/-! A handler is fixed by a multiplication scheme and the integer
dimensions. Neither the proof that a particular multiplication budget
is available nor its numerical cost is an input to the procedure. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Forest Meso Meso.Delay OnlineRect Internal Polynomial Run

structure Service where
  access : Kernel → ∀ m n p _b _d a : ℕ, Handler m n p a
  materialize : Kernel → ∀ m n p _b _s a : ℕ, Code (Held m n p a) (Tables n p m)

structure Correct (f : Service) (ε : ℝ) (c : ℕ) (D : ℝ) (P : ℕ[X]) : Prop where
  lower : 4 ≤ c
  pos : 0 < D
  access : ∀ (q : Kernel) (m n p b d w H : ℕ), Room m n p b d w H →
    Outer q (reach m) (8*b) (8*d) w H → ∀ a ≤ b,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R → Dense g h L C R →
      Serves (f.access q m n p b d a) g h (P.eval (h+H+m)) c b d w D ε P H A L C R
  materialize : ∀ (q : Kernel) (m n p b w H : ℕ), n ≤ 4*width m → p ≤ 4*width m →
    0 < b → b ≤ width m → Inner q (reach m) (reach m) (8*b) w H →
    ∀ s ≤ m, ∀ a ≤ b+s,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R →
      Meets ((f.materialize q m n p b s a).run (height g) A) (L,C,R)
        (applyW c b w s) (P.eval (h+H+m))

structure Driver (ε : ℝ) (c : ℕ) (D : ℝ) (P : ℕ[X]) where
  service : Service
  valid : Correct service ε c D P

structure Chips (m b d w u H : ℕ) where
  query : Kernel
  update : Kernel
  total : Kernel
  ask : Outer query (reach m) (8*b) (8*d) w H
  renew : Inner update (reach m) (8*b) (8*d) w H
  fill : Inner total (reach m) (reach m) (8*b) u H

end Rank2.OnlineDelay
