import Rank2.OnlineStart.Open
import Rank2.OnlineStart.Accept

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

@[macro_inline] def adapt {I : Type*} {α : Type} {V : I → Wire}
    {view : α → I} {f g : Flow A V} (r : FF' f view c b) (h : f = g) : FF' g view c b :=
  Eq.mp (congrArg (fun t => FF' t view c b) h) r

@[macro_inline] def assemble (d m n p : ℕ) (hd : 15 ≤ d) (B : Exterior.BerthData m p) :
    FF' (Start.enter hd n B.view) (Option.map (Seed.view (n:=n) (B:=B.view)))
      100000000 (budget m) := by
  let v := readBase d m n p (c:=1000000) (by decide)
  let g := beginLog B v (L:=Start.left d m n p) (leftBase d m n p (by decide))
  unfold Start.enter
  refine (g.retain.bind (b':=2050) ?_).mono (by decide) (paid m)
  intro z
  refine adapt (accept hd z) ?_
  cases z.view.first <;> rfl

@[noinline,nospecialize] def execute (d m n p : ℕ) (hd : 15 ≤ d) (B : Exterior.BerthData m p)
    {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (x : Storage (Start.Input d m n p) K) :=
  (assemble d m n p hd B).run g x

@[noinline,nospecialize] def enter : Enter :=
  fun d m n p hd B =>
    { run := fun g x => execute d m n p hd B g x
      ok := fun h _ _ hx => (assemble d m n p hd B).ok h hx
      same := fun h g x => (assemble d m n p hd B).same h g x }

end Rank2.OnlineStart

