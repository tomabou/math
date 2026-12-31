import Rank2.OnlineLocal.Device

/-! Two-axis queries used by the live-component pass. The area
is kept as a sparse bag; no ambient array is built on its behalf. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m q d k c a b t : ℕ} {I : Type}

def stateStage (d q : ℕ) (S : Bag (Fin m)) (R : Routing m) (i : Line m) :
    EF' (staged (W:=State d m) q S.view R.spec i) LensRun.view
      (LensRun.stageFee m q) (price m+43+(3*toll m+64)+1) := by
  rw [←Block.stateWire_val]
  let D := Block.stateWire d m
  exact EF'.charge D.cost (Block.stateWire_cost d m) (LensRun.staged D.val q S R i)

def entryCost (m : ℕ) := price m+43+(3*toll m+64)+1+1+1

@[macro_inline] def enter (q : ℕ) (S : Bag (Fin m)) (R : Routing m) (i : Line m)
    {p : Layout m q → (Line m → Bool) → Watch (State d m) I}
    (f : ∀ s : Seats m q, ∀ z : Selector m, FF' (p s.spec z.spec) id c b) :
    FF' (withRule q S.view R.spec i p) id (LensRun.stageFee m q+c) (entryCost m+b) := by
  let v := (stateStage d q S R i).forest.mono (c':=LensRun.stageFee m q+c)
    (Nat.le_add_right ..) le_rfl
  exact (v.bind (q:=fun x => p x.1 x.2) (next:=id)
    (fun u => (f u.1 u.2).mono (Nat.le_add_left ..) le_rfl)).pad (b:=entryCost m+b) (by unfold entryCost;omega)

def lastSeed (d m : ℕ) : EC (Code.pair (readSeed d m) (terminal d m)) 64 48 := by
  emit_ec

def probeSeed (d m : ℕ) (j : Bool) :
    EC (Code.pair (readSeed d m) (Code.pair (weights d m) (half d m j))) 64 48 := by
  emit_ec

def overhead (m b : ℕ) := 2*(entryCost m+(48+(b+3*toll m+76)+8))+4

def askCost (m q c t a : ℕ) := LensRun.stageFee m q + LensRun.questionFee m q c t a

@[macro_inline] def ask (e : Device d m k c b) (R : Routing m) (i : Fin m)
    (S : Bag (Fin m)) (j : Bool) {p : Layout m (k^2) → Lens.Exclude m}
    (f : ∀ s : Seats m (k^2), ∀ u, EC (p s.spec u) t a) :
    FF' (question e.spec R.spec i S.view j p) id (askCost m (k^2) c t a) (overhead m b) := by
  have hc : 64 ≤ LensRun.questionFee m (k^2) c t a := by
    unfold LensRun.questionFee LensRun.scanCost LensRun.seekCost;omega
  unfold question
  refine bothAt (b:=entryCost m+(48+(b+3*toll m+76)+8)) (fun x => ?_)
  refine enter (c:=LensRun.questionFee m (k^2) c t a) (b:=48+(b+3*toll m+76)+8)
    (k^2) S R (i,x) (fun s z => ?_)
  exact focusAt ((probeSeed d m j).mono hc le_rfl) (LensRun.askAt e.read s z (p:=p s.spec) (f s))

def growthCost (m q c : ℕ) := askCost m q c (Assign.fee m q+1) 3
def testCost (m q c : ℕ) := askCost m q c (2*toll m+128) (toll m+1)
def finalCost (m q c : ℕ) := LensRun.stageFee m q + LensRun.endFee m q c

def growAt (e : Device d m k c b) (R : Routing m) (i : Fin m) (S : Bag (Fin m)) :
    FF' (grow e.spec R.spec i S.view) id (growthCost m (k^2) c) (overhead m b) :=
  ask e R i S false (p:=Lens.within) LensRun.withinAt

def checkAt (e : Device d m k c b) (u : Records m) (i : Fin m) (S : Bag (Fin m)) :
    FF' (Round.check e.spec u.spec i S.view) id (testCost m (k^2) c) (overhead m b) :=
  ask e u.route i S true (p:=fun _ => Lens.owner u.spec i) (fun _ => LensRun.ownerAt u i)

def lastAt (e : Device d m k c b) (R : Routing m) (i : Fin m) (S : Bag (Fin m)) :
    FF' (Round.last e.spec R.spec i S.view) id (finalCost m (k^2) c) (overhead m b) := by
  have hc : 64 ≤ LensRun.endFee m (k^2) c := by
    unfold LensRun.endFee LensRun.checkFee;omega
  unfold Round.last
  refine bothAt (b:=entryCost m+(48+(b+3*toll m+76)+8)) (fun x => ?_)
  refine enter (c:=LensRun.endFee m (k^2) c) (b:=48+(b+3*toll m+76)+8)
    (k^2) S R (i,x) (fun s z => ?_)
  exact focusAt ((lastSeed d m).mono hc le_rfl)
    ((LensRun.endAt e.read s z).pad (b:=b+3*toll m+76) (by omega))

end Rank2.OnlineLocal.Visit
