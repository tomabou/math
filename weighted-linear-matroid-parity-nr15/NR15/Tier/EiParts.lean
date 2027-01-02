import NR15.Tier.CmStrip
import NR53.PageTransfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}


def Shared {n : ℕ} {D : Skew.Family F (Fin n) U} (R : Hubs D H) (S : Set H)
    (p : Page F) : Prop :=
  ∃ d f ι, Parts (view (atSize n p)) R S d f ι ∧
    NR15.Strip.Common (heavy (view (atSize n p))) d

theorem Ready.shared (h : Ready x R S) (k : Contact x R S g u) :
    Shared R S (x.inner g v u t l) := by
  refine ⟨_,_,_,h.parts (v:=v) (t:=t) (l:=l) k,?_⟩
  intro i j
  have a := h.lastSlot (j:=(x.panel g u).lft i) (b:=true) i (x.rowPart i)
  have b := h.lastSlot (j:=(x.panel g u).rgt j) (b:=false) j (x.colPart j)
  exact a.2.2.trans b.2.2.symm

theorem Shared.transfer {a : Argument F} {D : Skew.Family F (Fin (Book.size a)) U}
    {R : Hubs D H} (v : Shared R S (page a)) :
    ∃ d f ι, Parts a R S d f ι ∧ NR15.Strip.Common (heavy a) d := by
  obtain ⟨d,f,ι,y,g⟩ := v
  refine ⟨d,f,ι,⟨?_,?_,y.toScope,y.pure_inj,y.separatePos,y.side,y.recs,y.directSlot,
    y.fixed,y.low,y.singles,y.small,y.rows,y.cols,y.ltag,y.rtag,y.void⟩,g⟩
  · exact ⟨y.internal,y.dim,y.r,y.c,y.pin,y.pos,y.left,y.right,y.zero,y.grid⟩
  · exact ⟨y.both,y.pure,y.shared,y.absent⟩

end NR53.Packing

