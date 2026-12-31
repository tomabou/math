import Rank2.OnlineMeter.Final
import Rank2.UniformForest.Movement
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

theorem quiet_le {h : K → ℕ} {x : A K} {q : Code A Index}
    (h₀ : OnlineMeter.Quiet h x q) (n : ℕ) : OnlineMeter.Quiet h x (.le q (.number n)) := by
  simp only [OnlineMeter.Quiet,Code.run,Run.bind_peak,Run.step,
    show (q.run h x).peak = 0 from h₀,Nat.max_zero]

theorem quiet_both {h : K → ℕ} {x : A K} {q t : Code A Flag}
    (h₀ : OnlineMeter.Quiet h x q) (h₁ : OnlineMeter.Quiet h x t) : OnlineMeter.Quiet h x (bothTrue q t) := by
  simp only [OnlineMeter.Quiet,bothTrue,Code.run,Run.bind_peak,Run.step,
    show (q.run h x).peak = 0 from h₀]
  split <;> simp [show (t.run h x).peak = 0 from h₁]

theorem quiet_permit (h : K → ℕ) (x : A K) (b : ℕ) (e : Departure s) :
    OnlineMeter.Quiet h x (Meter.permit e b) :=
  let a := OnlineMeter.Quiet.flags (h:=h) (x:=x) e.flight.scope
  quiet_both (quiet_le ((OnlineMeter.Quiet.num _).add (a.mul 2)) _)
    (quiet_le ((OnlineMeter.Quiet.num _).add a) _)

def test (a t u b : ℕ) := decide (a+2*u ≤ b ∧ t+u ≤ b)

@[macro_inline] def permit (a t u b : ℕ) (ha : a=s.spent) (ht : t=s.delay)
    (hu : u=e.size) : EC (A:=A) (Meter.permit e b) c 1 where
  run _ _ := .step (test a t u b) 64
  ok := by
    intro K _ _ N h x y hx
    have hv := (Code.run_same (Meter.permit e b) h (height none) y).1.trans
      (Meter.permit_ok none y e b).1
    refine ⟨?_,(quiet_permit h y b e).symm,?_⟩
    · change test a t u b = _
      rw [ha,ht,hu,hv]
      rfl
    unfold Credit
    exact (show 64 ≤ 16384 by decide).trans
      ((rate_large _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  same := fun _ _ _ => .step

end Budget
end Rank2.UniformForest.Interior
