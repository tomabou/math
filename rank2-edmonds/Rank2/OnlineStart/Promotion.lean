import Rank2.OnlineStart.Reset
import Rank2.OnlineStart.Seed
import Rank2.UniformForest.Promote
import Rank2.UniformForest.Located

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

open Exterior

@[macro_inline] def ready (B : BerthData m p) (a : Choice B.state.model)
    (b : Slots.Book m m) (hb : B.state.saved.Grouped b) :
    Run (Located (B.view.promote a.view).state) :=
  let t := State.promoted B.state a.entries.data (filed a.entries) a.legal
  have ht := State.promoted_ok B.state a.entries.data (filed a.entries) a.legal
  .step ⟨t.val,b,ht.val,⟨hb.valid,hb.owner⟩,B.opposed⟩ (t.work+8)

theorem ready_ok (B : BerthData m p) (a : Choice B.state.model)
    (b : Slots.Book m m) (hb : B.state.saved.Grouped b) :
    (ready B a b hb).work ≤ 64*(m+1) ∧ (ready B a b hb).peak = 0 := by
  have ht := State.promoted_ok B.state a.entries.data (filed a.entries) a.legal
  exact ⟨(Nat.add_le_add_right ht.work 8).trans (by omega),rfl⟩

structure Data (n : ℕ) (B : Berth m p) where
  choice : Choice B.state
  known : Located (B.promote choice.view).state
  pin : Interior.Pins B.pins
  snapshot : Ports.Snapshot (B.promote choice.view).state
  first : Option (Fin n × Badge m p)

variable {G : Berth m p}
noncomputable def Data.view (z : Data n G) : EntranceLog n G :=
  ⟨z.choice.view,z.snapshot.view,z.first⟩

@[macro_inline] def Data.seed (z : Data n G) : Seed n G :=
  ⟨Guard.wrap z.view,Eq.mp (congrArg (fun h => Interior.Protect.Files (Start.lane h))
    (Guard.spec_wrap z.view).symm) ⟨z.known,⟨z.pin.saved,z.pin.correct⟩,z.snapshot.annex,z.snapshot.ledger⟩⟩

theorem Data.seed_eq (z : Data n G) : z.seed.view = Start.lane z.view := by
  simp only [Seed.view,Data.seed,Guard.spec_wrap]

end Rank2.OnlineStart

