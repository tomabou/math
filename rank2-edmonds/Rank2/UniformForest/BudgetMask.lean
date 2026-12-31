import Rank2.UniformForest.BudgetPermit
import Rank2.UniformForest.KeepSurvey
import Rank2.Forest.RowEarlier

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

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

theorem mask [Fintype I] [DecidableEq I] {f : I → Code A Flag} {S : Finset I}
    (hf : ∀ i, Reads h (f i) x (decide (i ∈ S))) :
    Neutral h (filterMask f) x S := by
  have h₀ := Queue.filter Finset.univ.toList hf
  unfold filterMask
  refine h₀.bind ?_
  convert Neutral.label h x S using 1
  congr 1
  ext i
  simp

theorem choose {b : Bool} {p q : Code A Flag}
    (hp : OnlineMeter.Quiet h x p) (hq : OnlineMeter.Quiet h x q) :
    OnlineMeter.Quiet h x (.cond (.flag b) p q) := by
  cases b <;> simp [OnlineMeter.Quiet,Code.run,Run.bind,Run.step,show (p.run h x).peak = 0 from hp,
    show (q.run h x).peak = 0 from hq]

theorem flagCharge (h : K → ℕ) (x : A K) (H : Draft.Shape e.flight.ledger)
    (i : s.origin.nodes) :
    Reads h (Meter.charge H i) x (decide (i ∈ Link.extras H)) := by
  refine ⟨(Code.run_same _ h (height none) x).1.trans (charge_ok none x H i).1,?_⟩
  exact choose rfl (choose rfl rfl)

theorem flagMark (h : K → ℕ) (x : A K) (D : Swing e) (i : s.Y.nodes) :
    Reads h (mark D i) x (decide (i ∈ queued D)) := by
  refine ⟨(Code.run_same _ h (height none) x).1.trans (marked_ok none x D i).1,?_⟩
  exact choose rfl (choose (choose rfl rfl) rfl)

theorem flagFits (h : K → ℕ) (x : A K) (e : Departure s) (U : Finset s.origin.nodes)
    (b : ℕ) : Reads h (Meter.fits e U b) x (decide (s.spent+2*e.size+U.card ≤ b)) :=
  let a := OnlineMeter.Quiet.flags (h:=h) (x:=x) e.flight.scope
  ⟨(Code.run_same _ h (height none) x).1.trans (Meter.fits_ok none x e U b).1,
    quiet_le (((OnlineMeter.Quiet.num _).add (a.mul 2)).add (OnlineMeter.Quiet.flags _)) b⟩

theorem admit (h : K → ℕ) (x : A K) (H : Draft.Shape e.flight.ledger)
    (b : ℕ) : Neutral h (Meter.admitted H b) x
      (if s.spent+2*e.size+(Link.extras H).card ≤ b then some (Link.extras H) else none) := by
  refine (mask (flagCharge h x H)).bind ?_
  refine Neutral.branch (flagFits ..) ?_
  by_cases h₀ : s.spent+2*e.size+(Link.extras H).card ≤ b
  · rw [ite_eq_left (decide_eq_true h₀),ite_eq_left h₀]
    exact .label ..
  rw [ite_eq_right (mt of_decide_eq_true h₀),ite_eq_right h₀]
  exact .label ..

end Budget
end Rank2.UniformForest.Interior
