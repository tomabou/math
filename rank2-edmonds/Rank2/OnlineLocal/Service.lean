import Rank2.OnlineLocal.StockReply
import Rank2.OnlineLocal.Equipment
import Rank2.OnlineLocal.Send

/-! The station plan is logically parametrized by an arbitrary
continuation. Its actual evaluator follows one request and sends back
an explicit saved record, independently of that continuation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.StationRun
open Online Local Local.Square UniformMM Forest UniformForest Polynomial
variable {m p d c b : ℕ}

abbrev Worker (d m p : ℕ) :=
  ∀ A B, Memory m p → Station.Next m p A B → Code (Both A (Station.Input d m p)) B

noncomputable def run (w : Worker d m p) (Y : Memory m p) :
    Flow (Station.Input d m p) (fun _ : Memory m p => Station.Chart m p) :=
  fun A B _ k => w A B Y k

def Rated (w : Worker d m p) (D ε : ℝ) (P : ℕ[X]) :=
  ∀ A B Y k, Station.Serves Y D ε P k (w A B Y k)

abbrev Works (w : Worker d m p) (c b : ℕ) :=
  ∀ u : UniformForest.State m p, FF' (run w u.model) UniformForest.State.model c b

noncomputable def routine (f : Frame m p) (a : Fast.Labels d (2*m)) (w : Worker d m p) :
    Routine d m p :=
  ⟨fun A B Y k => .seq (send A d f) (w _ B Y (receive f a Station.project k))⟩

noncomputable def prepare (d : ℕ) (f : Frame m p) :
    Code (Station.Input d m p) (Station.Input d m p) :=
  .pair .fst (.seq .snd (Square.change f))

noncomputable def saved (d m p : ℕ) :
    Code (Station.Input d m p) (Both (Point d) (Full m)) :=
  .pair .fst (.seq .snd .fst)

noncomputable def result (f : Frame m p) (a : Fast.Labels d (2*m)) (w : Worker d m p)
    (Y : Memory m p) :
    Flow (Station.Input d m p) (fun _ : Square.Label m p => Answer m p) :=
  ((Flow.after (prepare d f) (run w Y)).save (saved d m p)).bind fun y =>
    Local.relay (Square.after f a (Station.project y)) (fun z => (y,z))

theorem result_eq (f : Frame m p) (a : Fast.Labels d (2*m)) (w : Worker d m p)
    (Y : Memory m p) (D E : Wire) (no : Code D E) (k : ∀ _ : Square.Label m p,
      Code (Both D (Answer m p)) E)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Both D (Station.Input d m p) K) :
    (result f a w Y D E no k).run h x = (Square.run (routine f a w) Y D E no k).run h x := by
  simp only [result,Flow.bind,Flow.save,Flow.after,prepare,saved,run,Square.run,routine,
    Square.send,Code.run,Run.bind,Run.pure,Nat.zero_add,Nat.add_zero,Nat.zero_max,Nat.max_zero]
  rfl

end Rank2.OnlineLocal.StationRun
