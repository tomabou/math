import Rank2.OnlineMeter.Quiet
import Rank2.UniformForest.KeepSurvey

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


open Forest.BudgetCode Forest.Bfs.Device
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {x : A K} 

theorem lockReads (h : K → ℕ) (x : A K) (f : Journal Y) :
    UniformForest.Reads h (locks f) x f.frozen := by
  have hl : Run.Meets ((locks f).run h x) f.frozen (Fintype.card Y.nodes*3) 0 :=
    Code.tab_meets (w:=1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact ⟨hl.1,Nat.eq_zero_of_le_zero hl.2.2⟩

theorem markReads (h : K → ℕ) (x : A K) (f : Journal Y) (i : Fin m) :
    UniformForest.Reads h (BudgetCode.mark (A:=A) Y i) (x,f.frozen)
      (Charge.freeze Y.forest Y.frozen f.frozen i) := by
  refine ⟨(Code.run_same _ _ (height none) _).1.trans (mark_ok none x f i).1,?_⟩
  unfold BudgetCode.mark
  cases Y.frozen i <;> split <;> rfl

theorem lockTrace (h : K → ℕ) (x : A K) (f : Journal Y) :
    Neutral h (frozenFlags f) x (Charge.freeze Y.forest Y.frozen f.frozen) :=
  Queue.keep id (lockReads h x f) (Neutral.collect fun i => Neutral.readFlag (markReads h x f i))

end Rank2.OnlineMeter

