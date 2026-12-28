import GMP.Panels.SheetStack
import GMP.Panels.SheetPayload
import GMP.Panels.SheetRoots

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open GMP.Certificate
open scoped symmDiff

/-- The cumulative semantic state. It contains one finite sheet per day. -/
structure Bag (h : FrozenChart G s t k a) where
  days : ℕ
  log : h.Roll days
  reg : log.Regular h.plate

theorem Sheet.Regular.reduced {h : FrozenChart G s t k a} {I R : Type}
    [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] {p : h.Sheet I R}
    (reg : p.Regular h.plate) : h.Reduced p.residual :=
  h.reduction (I := UMP.Shell.Chain.V I R) (P := p.frame) reg

namespace Bag

variable {h} (B : h.Bag)

noncomputable def table : h.Plate := B.log.residual
noncomputable def proposal : UMP.Selection m := B.log.proposal
noncomputable def spent : Finset (Fin n) := Sheet.spent B.log
noncomputable def free : Finset (Fin n) := h.roots \ B.spent
noncomputable def count : h.Group → ℕ := B.log.height

theorem reduced : h.Reduced B.table := B.reg.reduced

theorem sub : B.spent ⊆ h.roots := Sheet.sub B.log

theorem length : B.proposal.card = B.days*(2*k+1) := by
  rw [proposal,B.reg.card,Fintype.card_prod,Fintype.card_fin,Scene.Day.card]

theorem cost : B.spent.card = 2*B.days := by
  rw [spent,B.reg.spent_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]

theorem counts : h.Exact B.spent B.proposal := ⟨B.sub,B.days,B.cost,B.length⟩

theorem size : Face.Stair.size h.group B.proposal = B.count := B.reg.size

theorem count_at (g : h.Group) : B.count g = (part h.group B.proposal g).card :=
  congrFun B.size.symm g

theorem count_live (active : 0 < B.count g) : h.present g (B.count g) :=
  B.log.height_present active

end Bag

def zeroRoll : h.Roll 0 := ⟨fun i => Fin.elim0 i.1,fun i => Fin.elim0 i.1⟩

noncomputable def emptyBag : h.Bag :=
  ⟨0,h.zeroRoll,(Residue.vacant h.plate h.zeroRoll.frame).1⟩

theorem empty_table : h.emptyBag.table = h.plate :=
  (Residue.vacant h.plate h.zeroRoll.frame).2

theorem empty_proposal : h.emptyBag.proposal = ∅ := Finset.card_eq_zero.mp (h.emptyBag.length.trans (Nat.zero_mul _))
theorem empty_spent : h.emptyBag.spent = ∅ := Finset.card_eq_zero.mp h.emptyBag.cost

theorem empty_count (g : h.Group) : h.emptyBag.count g = 0 := by
  rw [h.emptyBag.count_at,h.empty_proposal,Face.Stair.part,empty_inter,card_empty]
end GMP.Panels.FrozenChart
