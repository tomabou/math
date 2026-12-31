import Rank2.Large.Order
import Rank2.Large.Inspect

/-! Displacing the point advances all controls first, then carries
the growing batch histories to the resulting epoch. -/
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

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}

def change (P : Program d m s q c I J C U B) (M : Label m C) (v : View m I J C U)
    (r : Slots m q J B) (W : Finset (Fin m)) :
    Flow (Both (Control.Tape m s I J C U) (History.Tape m s q I J B))
      (Both (Control.Tape m s I J C U) (History.Tape m s q I J B))
      (View m I J C U × Slots m q J B) :=
  ((Control.advance P M v W).left _).bind fun v' =>
    ((History.readRoll P v v' r).right _).map (v',·)

def slide (P : Program d m s q c I J C U B) (M : Label m C) (v : View m I J C U)
    (r : Slots m q J B) (W : Finset (Fin m)) :
    Flow (Desk d m s q I J C U B) (Desk d m s q I J C U B)
      (View m I J C U × Slots m q J B) :=
  (change P M v r W).right _

structure Next (t t' : Control m s I J C U K) (y y' : History m s q I J B K) : Prop where
  view : t.toView.Next t'.toView
  log : y.Next y'

def credit (P : Program d m s q c I J C U B)
    (t t' : Control m s I J C U K) (y y' : History m s q I J B K) :=
  P.controlCost t.toView t'.toView +
    P.historyCost (request P t.toView) (request P t'.toView) y y'

def nextCost (P : Program d m s q c I J C U B) :=
  inspectCost P + (P.checkCost + P.rollCost)

def nextPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  max (inspectPeak P b) (max (P.checkPeak b) (P.rollPeak b))

section
omit [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq C] [DecidableEq U]
  [DecidableEq K]

omit [Fintype I] [Fintype J] [Fintype B] [Fintype C] [Fintype U] [Online.Address I] [Online.Address U] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem Next.refl (t : Control m s I J C U K) (y : History m s q I J B K) : Next t t y y :=
  ⟨.refl _,.refl _⟩

omit [Fintype I] [Fintype J] [Fintype B] [Fintype C] [Fintype U] [Online.Address I] [Online.Address U] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem Next.trans (h : Next t t' y y') (h' : Next t' t'' y' y'') : Next t t'' y y'' :=
  ⟨h.view.trans h'.view,h.log.trans h'.log⟩

omit [Online.Address I] [Online.Address U] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem credit_join (P : Program d m s q c I J C U B) (h : Next t t' y y')
    (h' : Next t' t'' y' y'') :
    credit P t t' y y' + credit P t' t'' y' y'' = credit P t t'' y y'' := by
  unfold credit
  rw [add_add_add_comm,P.control_join h.view h'.view,P.history_join
    (h.view.request_le P) (h'.view.request_le P) h.log h'.log]

omit [Online.Address I] [Online.Address U] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem credit_self (P : Program d m s q c I J C U B)
    (t : Control m s I J C U K) (y : History m s q I J B K) :
    credit P t t y y = 0 := by
  rw [credit,P.control_self,P.history_self,Nat.add_zero]

omit [Online.Address I] [Online.Address U] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem credit_fit (hf : P.Fits) (hw : t'.site.W.card ≤ P.maximum) :
    credit P t t' y y' ≤ P.controlCap + P.historyCap :=
  Nat.add_le_add (P.control_fit hf hw) (P.history_fit hf)

end

variable {W : Finset (Fin m)}


theorem slide_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hy : y.Sound P g b D t) (hw : t.W ⊆ W) (x : Fin m → K) :
    ∃ t' y', Next t t' y y' ∧ t'.W = W ∧ t'.Sound P M g b D A i ∧ y'.Sound P g b D t' ∧
      Flow.Holds (slide P M t.toView y.slots W) (height g)
        (desk P z D i x t y) (desk P z D i x t' y') (t'.toView,y'.slots)
        (P.checkCost + P.rollCost + credit P t t' y y') (max (P.checkPeak b) (P.rollPeak b)) := by
  obtain ⟨t',hn,hw',ht',h₁⟩ := Control.advance_ok ht he hw
  obtain ⟨y',hn',hy',h₂⟩ := History.next_ok he.toReady hy ht ht' hn
  have h₃ := Flow.Holds.bind (f := fun v' =>
    ((History.readRoll P t.toView v' y.slots).right
      (Control.Tape m s I J C U)).map (v',·)) (h₁.left (C := History.Tape m s q I J B) y.tape)
    ((h₂.right (C := Control.Tape m s I J C U) (t'.tape P D i)).map (t'.toView,·))
  rw [add_add_add_comm] at h₃
  exact ⟨t',y',⟨hn,hn'⟩,hw',ht',hy',h₃.right (C := Kit d m I J) (kit z D x)⟩

end Rank2.Large.Trial
