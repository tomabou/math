import Rank2.UniformForest.BudgetChoice
import Rank2.Forest.RowDirectory
import Rank2.UniformForest.Winning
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

open GroupWrite Queue.Ports

theorem metadata (h : K → ℕ) (x : A K) (D : Swing e) :
    Neutral h (RowDirectory.active D) x (membership D) := by
  refine Neutral.collect (f:=phase D) (u:=membership D) ?_
  intro i
  unfold phase membership
  refine Neutral.branch (b:=s.Y.forest.active i) ⟨rfl,rfl⟩ ?_
  cases he : s.Y.forest.active i
  · refine Neutral.branch (b:=D.Z.forest.active i) ⟨rfl,rfl⟩ ?_
    cases D.Z.forest.active i <;> exact Neutral.label ..
  rw [show D.Z.forest.active i = true from D.H.draft.extendsOld i he]
  exact Neutral.label ..

theorem withDirectory {Z : Wire} {F : Flow (Both A (Directory Y.nodes)) (fun _ : I => Z)}
    (i : I) (z : Z K)
    (hf : Returns h F (x,size Y) i z) :
    Returns h (.keep (GroupWrite.sizes Y) F) x i z := by
  have hs := Queue.sizes h x Y
  unfold Flow.keep
  refine Returns.after (x:=(x,size Y)) ?_ hf
  simp only [Reads,Code.run,Run.bind,Run.pure,hs.1,hs.2,Nat.max_zero,and_self]

theorem climbed (h : K → ℕ) (x : A K) (Y Z : Memory m p) (i : Fin m) :
    Reads h (climb Y Z i) ((x,size Y),size Z) (rise Y Z i) := by
  let y : TableOf (TableOf A Y) Z K := ((x,size Y),size Z)
  have ha : OnlineMeter.Quiet h y (BudgetCode.atVertex Z i) := OnlineMeter.Quiet.level Z i _
  have hb : OnlineMeter.Quiet h (A:=TableOf A Y) (x,size Y) (BudgetCode.atVertex Y i) :=
    OnlineMeter.Quiet.level Y i _
  refine ⟨(Code.run_same _ h (height none) y).1.trans (climb_ok none x Y Z i).1,?_⟩
  change ((climb Y Z i).run h y).peak = 0
  simp only [climb,Code.run,Run.bind_peak,Run.pure,Run.step,
    show ((BudgetCode.atVertex Z i).run h y).peak = 0 from ha,
    show ((BudgetCode.atVertex Y i).run h y.1).peak = 0 from hb]
  split <;> rfl

theorem climbing (h : K → ℕ) (x : A K) (Y Z : Memory m p) :
    Neutral h (taller Y Z) x (rise Y Z) := by
  refine withDirectory _ _ (withDirectory _ _ ?_)
  obtain ⟨_,hh⟩ := Neutral.collect (f:=fun i => Flow.readFlag (climb Y Z i))
    (u:=rise Y Z) (fun i => Neutral.readFlag (climbed h x Y Z i))
  exact ⟨_,hh.bind (q:=fun i => Flow.send (V:=fun _ => A) i (.seq .fst .fst))
    (Trace.send (V:=fun _ => A) h _ _ (.seq .fst .fst))⟩

end Budget
end Rank2.UniformForest.Interior
