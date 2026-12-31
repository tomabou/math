import Rank2.Large.Seeding
import Rank2.Large.Counters

/-! One complete trial. The numerical point and the success bit are
produced by a single execution, with its own work and height bounds. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq C] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}


def start (P : Program d m s q c I J C U B) (M : Label m C) (i : Fin c) :
    Flow (Both (Control.Source m I J) (History.Source m I J))
      (Both (Control.Tape m s I J C U) (History.Tape m s q I J B))
      (View m I J C U × Slots m q J B) :=
  ((Control.beginAt P M i).left _).bind fun v =>
    ((History.beginAt P v).right _).map (v,·)

def build (P : Program d m s q c I J C U B) (M : Label m C) (i : Fin c) :
    Flow (Input d m I J) (Desk d m s q I J C U B) (View m I J C U × Slots m q J B) :=
  ((start P M i).right _).pre prepare

def solve (P : Program d m s q c I J C U B) (M : Label m C) (hc : 0 < c) :
    Flow (Input d m I J) (Point m) Bool :=
  (build P M ⟨0,hc⟩).bind fun u => loop P M (P.steps+c) ⟨0,hc⟩ 0 u.1 u.2

def buildCost (P : Program d m s q c I J C U B) :=
  prepareCost P + (P.beginCost + (P.blankCost + (P.rollCost + P.historyCap)))

def buildPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  max 2 (max (P.beginPeak b) (max (P.blankPeak b) (P.rollPeak b)))

def work (P : Program d m s q c I J C U B) :=
  buildCost P + ((P.steps+c)*(nextCost P+6) + c*(10*P.W+6) + (P.controlCap+P.historyCap))

def peak (P : Program d m s q c I J C U B) (b : ℕ) := max (buildPeak P b) (loopPeak P b)


theorem build_ok (he : Ready P M g b z D) (hc : 0 < c) :
    ∃ A t y, Equipped P M g b z D A ∧ State P M g b D A ⟨0,hc⟩ 0 0 t y ∧
      Flow.Holds (build P M ⟨0,hc⟩) (height g) (z,D.data) (desk P z D ⟨0,hc⟩ 0 t y)
        (t.toView,y.slots) (buildCost P) (buildPeak P b) := by
  let i : Fin c := ⟨0,hc⟩
  obtain ⟨A,t,ha,hw,ht,h₁⟩ := Control.begin_ok he i
  obtain ⟨y,hy,h₂⟩ := History.begin_ok he t ht.groups.valid
  have hx : Position D M.S t.W 0 g b 0 P.batchSize := by
    rw [hw]
    exact Position.start D M.S g he.two _
  have h₃ := Flow.Holds.bind
    (f := fun v => ((History.beginAt P v).right (Control.Tape m s I J C U)).map (v,·))
    (h₁.left (C := History.Source m I J) (D.Rᵀ,raw D.C D.L))
    ((h₂.right (C := Control.Tape m s I J C U) (t.tape P D i)).map (t.toView,·))
  refine ⟨A,t,y,ha,⟨ht,hy,?_,hx,Nat.zero_le _⟩,?_⟩
  · exact fun k hk => (Nat.not_lt_zero _ hk).elim
  · exact (h₃.right (C := Kit d m I J) (kit z D 0)).pre (prepare_ok he.fits z D g)


theorem solve_ok (he : Ready P M g b z D) (hc : 0 < c) :
    ∃ x f, Verdict D M.S g b P.steps P.rate x f ∧
      Flow.Holds (solve P M hc) (height g) (z,D.data) x f (work P) (peak P b) := by
  obtain ⟨A,t,y,ha,hs,h₁⟩ := build_ok he hc
  obtain ⟨x,f,t',y',_,hw,hv,h₂⟩ := loop_ok ha (P.steps+c) hs (Nat.le_add_right _ _)
  have h₃ := Flow.Holds.bind (f := fun u : View m I J C U × Slots m q J B =>
    loop P M (P.steps+c) ⟨0,hc⟩ 0 u.1 u.2) h₁ h₂
  refine ⟨x,f,hv,h₃.weaken (Nat.add_le_add_left ?_ _) le_rfl⟩
  rw [budget,Nat.sub_zero]
  exact Nat.add_le_add_left (credit_fit he.fits hw) _

end Rank2.Large.Trial
