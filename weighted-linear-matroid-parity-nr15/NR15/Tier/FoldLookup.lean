import NR15.Tier.FoldLight
import NR15.Root.Enumeration
/-! Sparse lists requested by the static ledger. Each slot stores
all immediate children, including the binary children not assigned
directory slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open NR15.Root.DNS (Stack)
def Cell (p : Level.Sound n x) (q : Slot x) (j : Fin n) :=
  (Core p q).filter fun i => i ∈ Level.cell x (bot q + 1) j
def Children (p : Level.Sound n x) (q : Slot x) :=
  Finset.univ.filter fun j => (Cell p q j).Nonempty

abbrev Lists := (Ids × Ids × Ids) × (Ids × Ids × Ids) × Ids × (Mem Ids × Mem Ids) × Mem ℕ
abbrev Extras := Mem Lists
def body (z : Lists) := z.1.1
def core (z : Lists) := z.1.2.1
def light (z : Lists) := z.1.2.2
def bodyRows (z : Lists) := z.2.1.1
def lightRows (z : Lists) := z.2.1.2.1
def fringe (z : Lists) := z.2.1.2.2
def children (z : Lists) := z.2.2.1
def axes (z : Lists) := z.2.2.2.1.1
def axisRows (z : Lists) := z.2.2.2.1.2
def exitAt (z : Lists) := z.2.2.2.2

def Names (s : Ids) (S : Finset (Fin n)) := Stack.Lists s (S.image Fin.val)

structure Listed (p : Level.Sound n x) (q : Slot x) (z : Lists) : Prop where
  body : Names (Fold.body z) (Body p q)
  core : Names (Fold.core z) (Core p q)
  light : Names (Fold.light z) (Light p q)
  bodyRows : Names (Fold.bodyRows z) (black x (Body p q))
  lightRows : Names (Fold.lightRows z) (black x (Light p q))
  fringe : Names (Fold.fringe z) (Body p q \ Core p q)
  children : Names (Fold.children z) (Children p q)
  axes : ∀ j : Fin n, Names (Fold.axes z j.val) (Cell p q j)
  axisRows : ∀ j : Fin n, Names (Fold.axisRows z j.val) (black x (Cell p q j))
  exitAt : ∀ i ∈ Body p q \ Core p q, Fold.exitAt z i.val =
    Level.boundary x (hub p q).val i.val

def More (p : Level.Sound n x) (y : Extras) :=
  ∀ q : Slot x, Listed p q (y q.val)

end NR15.Tier.Fold
