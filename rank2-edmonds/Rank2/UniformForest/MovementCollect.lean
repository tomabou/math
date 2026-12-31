import Rank2.UniformForest.MovementRecent
import Rank2.UniformForest.Gain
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

open OnlineAssets OnlineSecant Inspect Meso Meso.Delay
namespace Movement
variable {N : ℕ} {o : Report s.Y} {e : Departure s} {Y₀ : Code A (Point m)}

inductive Decision (s : Lane m p) where
  | gain
  | done
  | move (q : Movement s)

noncomputable def Decision.view : Decision s → Epoch.Outcome s
  | .gain => .gain
  | .done => .rest
  | .move q => .moved q.view

@[macro_inline] def collect (x : Inspect.Files r₀ c a) (y : OnlineDelay.Access M c t)
    (u : Movement s) (z : ℕ) (hz : z=s.delay)
    (v : EC Y₀ c 1) (h : 4096+3*a ≤ c) :
    FF' (Outcome.collect r₀ M u.view Y₀) Decision.view c (nav a t+2+1) := by
  refine (trial (e:=u.view) x (recent y u z hz (by omega)) v (by omega)).bind ?_
  rintro (_|_)
  · exact FF'.send (view:=Decision.view) (.move u) EC.arg
  · exact FF'.send (view:=Decision.view) .gain EC.arg

@[macro_inline] def depot (x : Inspect.Files r₀ c a) (y : OnlineDelay.Access M c t)
    (h : Inspect.Files.size a t+1 ≤ c) :
    OnlinePile.Accessor (r₀.depot M) c (Inspect.Files.size a t) :=
  ⟨x.source.seq y.center,x.base y h,x.display y⟩

abbrev rate (a t : ℕ) := Inspect.Files.size a t

@[macro_inline] def award (x : Inspect.Files r₀ c a) (y : OnlineDelay.Access M c t)
    (hd : 15 ≤ d) (b : Background s) (i : Fin n) (e : Badge m p)
    (h : 65536+4*rate a t ≤ c) :
    FF' (Outcome.award hd r₀ M i e) Decision.view c (36+2+1) := by
  have ha : a+1 ≤ rate a t := by unfold rate Inspect.Files.size;omega
  refine (Gain.run (L:=fun _ => r₀.first i) hd (x.grid.up (Nat.le_of_succ_le ha))
    (x.base y (by change rate a t+1 ≤ c;omega)) ?_ (x.point.up (Nat.le_of_succ_le ha)) e h).bind ?_
  · exact fun _ k => (Inspect.Files.liftLeft x.held b.depth b.held (by omega) i k).up ha
  exact fun _ => FF'.send (view:=Decision.view) .gain EC.arg

end Movement
end Rank2.UniformForest.Interior
