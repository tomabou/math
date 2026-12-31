import Rank2.Large.Respond

/-! One complete search and its numerical output at a fixed
position, including the updates to every passed equation register. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
  {Q : Matrix t.Z t.Y K} {S : Finset (Fin m)} {o : Option (Finset (Fin m))}

def inspect (P : Program d m s q c I J C U B) (v : View m I J C U) (r : Slots m q J B) :
    Flow (Desk d m s q I J C U B) (Desk d m s q I J C U B)
      (Slots m q J B × Option (Finset (Fin m))) :=
  ((perform P v r).pre (.pair .arg (observe P v))).bind fun a =>
    (respond P v a.2).map (a.1,·)

def inspectCost (P : Program d m s q c I J C U B) :=
  P.observeCost + searchCost P + (m*26 + pointCost P)

def inspectPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  max (max (P.currentBound b) (searchPeak P b)) (pointPeak P b)


theorem inspect_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hy : y.Sound P g b D t)
    (hx : Position D M.S t.W x g b j P.batchSize) (hj : j ≤ P.steps) :
    ∃ y' x' o, History.Next y y' ∧ y'.Sound P g b D t ∧ Result P M g b D i j x t y' x' o ∧
      Flow.Holds (inspect P t.toView y.slots) (height g)
        (desk P z D i x t y) (desk P z D i x' t y') (y'.slots,o)
        (inspectCost P + P.historyCost (request P t.toView) (request P t.toView) y y')
        (inspectPeak P b) := by
  have hw := Control.size (t := t) hx hj
  obtain ⟨Q,hQ,hr,h₁⟩ := observe_ok he.toReady ht hx hj y
  obtain ⟨y',o,hn,hy',hf,h₂⟩ := perform_ok he ht hy hw hr
  obtain ⟨x',o',hv,h₃⟩ := respond_ok he ht hx hw hy' hQ hr hf
  have h₀ : Meets ((Code.arg : Code (Desk d m s q I J C U B) _).run
      (height g) (desk P z D i x t y)) (desk P z D i x t y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ := h₂.pre (pair_meets h₀ h₁)
  simp only [Nat.zero_add,Nat.zero_max] at h₄
  refine ⟨y',x',o',hn,hy',hv,Flow.Holds.weaken
    (Flow.Holds.bind h₄ (h₃.map (y'.slots,·))) ?_ le_rfl⟩
  unfold inspectCost
  omega

end Rank2.Large.Trial
