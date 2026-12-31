import Rank2.OnlineStart.Install
import Rank2.Online.Initial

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

def cost (m : ℕ) := 1000*(m+1)+Queue.charge m+Ports.budget m

variable {f : Code A (Forecast.Rows m)}
open Exterior

@[macro_inline] def launch (B : BerthData m p)
    (t : UniformForest.Reader q c b) (h : EC f c b)
    (hl : ∀ i j, EC (L i j) c b) (hc : 4*b+530 ≤ c) :
    FF' (EntranceLog.launch B.view q L f) Data.view c (cost m) := by
  let g := B.state.saved.grouped
  have hg := B.state.saved.grouped_ok
  let l := Layout.make B.state g.val hg.val B.opposed
  let z := reset (Z:=fun i j => q (.terminal i (.inl j))) l B.spots B.valid
    (fun i j => t.slot _) (by omega)
  let w := Queue.charge m + 1 + (Ports.budget m + (24+2+1) + 1) + 1 + 64*(m+1) + 1
  -- A physical header may also carry an eager copy of the Line m dictionary.
  refine FF'.pad (FF'.charge (b:=indexCost m) (Run.step () (indexCost m))
    ⟨le_rfl,rfl⟩ (FF'.charge g ⟨hg.work,Nat.eq_zero_of_le_zero hg.peak⟩
    (z.bind (b':=w) ?_))) ?_
  · intro a
    let e := ready B a g.val hg.val
    have he := ready_ok B a g.val hg.val
    exact FF'.charge e (b:=64*(m+1)) ⟨he.left,he.right⟩
      (install (G:=B.view) a e.val ⟨B.spots,B.valid⟩ t h hl hc)
  · have hu := Saved.group_budget m
    unfold cost w indexCost
    omega

@[noinline,nospecialize] def startEval (q₀ : Guard (Circuit.Reader A (Key m (Channel p) Unit)))
    (L₀ : Guard (Bank A (Fin n) (Line m))) (f₀ : Guard (Code A (Forecast.Rows m))) (z : BerthData m p)
    (t : UniformForest.Reader q₀.spec c b) (h : EC f₀.spec c b) (hl : ∀ i j, EC (L₀.spec i j) c b)
    (hc : 4*b+530 ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (launch z t h hl hc).run hh xx

@[noinline,nospecialize] def start (q₀ : Guard (Circuit.Reader A (Key m (Channel p) Unit)))
    (L₀ : Guard (Bank A (Fin n) (Line m))) (f₀ : Guard (Code A (Forecast.Rows m))) (z : BerthData m p)
    (t : UniformForest.Reader q₀.spec c b) (h : EC f₀.spec c b) (hl : ∀ i j, EC (L₀.spec i j) c b)
    (hc : 4*b+530 ≤ c) :
    FF' (EntranceLog.launch z.view q₀.spec L₀.spec f₀.spec) Data.view c (cost m) where
  run hh xx := startEval q₀ L₀ f₀ z t h hl hc hh xx
  ok := fun hh _ _ hrep => (launch z t h hl hc).ok hh hrep
  same := fun hh ll xx => (launch z t h hl hc).same hh ll xx

@[macro_inline] def logEC (z : BerthData m p) (t : UniformForest.Reader q c b) (h : EC f c b)
    (hl : ∀ i j, EC (L i j) c b) (hc : 4*b+530 ≤ c) :
    FF' (EntranceLog.launch z.view q L f) Data.view c (cost m) :=
  Guard.call (P:=fun q => (UniformForest.Reader q c b) → FF' (EntranceLog.launch z.view q L f) Data.view c (cost m))
    (fun q₀ t => Guard.call (P:=fun L => (∀ i j, EC (L i j) c b) → FF' (EntranceLog.launch z.view q₀.spec L f) Data.view c (cost m))
    (fun L₀ hl => Guard.call (P:=fun f => (EC f c b) → FF' (EntranceLog.launch z.view q₀.spec L₀.spec f) Data.view c (cost m))
    (fun f₀ h => start q₀ L₀ f₀ z t h hl hc) f h) L hl) q t

end Rank2.OnlineStart

