import Rank2.Large.Order
import Rank2.Large.Couple
import Rank2.Large.RequestRead

/-! A change of epoch requires no action on stored equations.
The right bank and the registry banks are extended on all levels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}

namespace Program
variable (P)
def dictionaryCost :=
  Fintype.card B*(22*P.kernels.N+4) + q*Layers.rollCost P.kernels.N (Fintype.card B)

def rollCost := Request.total P + (Request.total P + P.dictionaryCost)

def rollPeak (b : ℕ) :=
  max (Residual.peak P.kernels.N P.kernels.c b)
    (Residual.peak P.kernels.N P.kernels.c (P.level b))

end Program

namespace History

def roll (P : Program d m s q c I J C U B) (a a' : Request m I B) (r : Slots m q J B) :
    Flow (Tape m s q I J B) (Tape m s q I J B) (Slots m q J B) :=
  (Bank.roll P.rightMM a.rows a'.rows r.marks).couple
    (Layers.roll P.kernels.product a.registers a'.registers r.masks) Slots.mk

omit [Online.Address C] [Online.Address U] in
theorem roll_ok (he : Ready P M g b z D)
    (hy : y.SoundAt P g b D t a) (ha : a.Larger a') :
    ∃ y' : History m s q I J B K, y.Next y' ∧ y'.SoundAt P g b D t a' ∧
      Flow.Holds (roll P a a' y.slots) (height g) y.tape y'.tape y'.slots
        (P.dictionaryCost + P.historyCost a a' y y') (P.rollPeak b) := by
  obtain ⟨J',T',hj,ht,h₁⟩ := Bank.roll_ok he.right hy.bank ha.rows 0 0
  obtain ⟨x,hx,hr,h₂⟩ := Layers.roll_ok he.kernel.limits ha.registers hy.levels (Fintype.card C)
  let y' : History m s q I J B K := ⟨J',T',x⟩
  refine ⟨y',⟨hj,hx⟩,⟨ht,hr⟩,Flow.Holds.weaken (h₁.couple h₂ Slots.mk) ?_ le_rfl⟩
  dsimp only [Program.dictionaryCost,Program.historyCost,y']
  rw [finrank_bot,add_add_add_comm]

/-- The continuation receives two lists of masks after checking the
group membership at both endpoints of the transition. -/
def readRoll (P : Program d m s q c I J C U B) (v v' : View m I J C U)
    (r : Slots m q J B) :
    Flow (Tape m s q I J B) (Tape m s q I J B) (Slots m q J B) :=
  (Request.readAll P v).bind fun a =>
    (Request.readAll P v').bind fun a' => roll P a a' r

omit [Online.Address C] [Online.Address U] in
theorem next_ok [DecidableEq U] (he : Ready P M g b z D)
    (hy : y.Sound P g b D t) (ht : t.Sound P M g b D A i)
    (ht' : t'.Sound P M g b D A i') (hv : t.toView.Next t'.toView) :
    ∃ y' : History m s q I J B K, y.Next y' ∧ y'.Sound P g b D t' ∧
      Flow.Holds (readRoll P t.toView t'.toView y.slots) (height g)
        y.tape y'.tape y'.slots
        (P.rollCost + P.historyCost (request P t.toView) (request P t'.toView) y y')
        (P.rollPeak b) := by
  have h := Instance.continues (D := D) (α := t.site) (β := t'.site)
    hv.coords hv.left hv.zones ht.right.chart ht'.right.chart
  obtain ⟨y',hn,hy',h₁⟩ := roll_ok he ⟨hy.bank,hy.levels.later hv.zones h⟩ (hv.request_le P)
  have h₂ := Request.readAll_ok he.fits (v := t.toView) ht.groups.valid (height g) y.tape
  have h₃ := Request.readAll_ok he.fits (v := t'.toView) ht'.groups.valid (height g) y.tape
  refine ⟨y',hn,hy',?_⟩
  rw [Program.rollCost,add_assoc,add_assoc]
  exact h₂.bind (f := fun a => (Request.readAll P t'.toView).bind
    fun a' => roll P a a' y.slots) (h₃.bind (f := fun a' => roll P (request P t.toView)
      a' y.slots) h₁)

end History
end Rank2.Large.Trial
