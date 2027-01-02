import NR15.Flag.DirectErase
import NR15.Flag.OrderedBoard

/-! A stored ledger identifies the numerical slot, the shade and
current price and, separately, the immutable label record. Retaining
a slot does not retain its previous label identifier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

abbrev Packet := Ids × Mem Bool × Mem ℤ × Mem ℕ
def count (x : Packet) := x.1.1
def name (x : Packet) := x.1.2
def black (x : Packet) := x.2.1
def price (x : Packet) := x.2.2.1
def token (x : Packet) := x.2.2.2
def wanted (x : Packet) (u : Bool) (i : ℕ) := u = false ∨ black x i = true

structure Stores (d : Ledger F N L) (x : Packet) : Prop where
  len : count x = d.n
  unique : Set.InjOn (name x) (range (count x))
  color : ∀ i, d.tint i = TF.tone (black x i.val)
  price : ∀ i, d.price i = Bundle.price x i.val

def Tagged (d : Ledger F N L) (x : Packet) (D : ℕ → Finset L) :=
  ∀ i, D (token x i.val) = d.marks i

def Shows (d : Ledger F N L) (x : Packet) (φ : Module.Dual F (Fin N → F)) (u : Bool) (M : Mem F) :=
  ∀ i, wanted x u i.val → M (name x i.val) = φ (d.column i)

abbrev Job (F : Type) := Roster.Board F × ℕ × ℤ
def wires (y : Job F) := y.1.1.1.2.1
def sheet (y : Job F) (u : Bool) : Issue.Input F := (y.1,u,y.2.1)
def stage (y : Job F) (u : Bool) := Issue.stage (sheet y u)
def net (y : Job F) := tab 0 (Wires.len (wires y).1) fun i =>
  Wires.rates (wires y).1 i - y.2.2
def issued (y : Job F) : Packet :=
  ((Wires.len (wires y).1,Issue.after (Issue.view (sheet y false))),
   Wires.palette (wires y).1,net y,Issue.fresh (sheet y false))

theorem serial {y : Job F} (h : i < count (issued y)) :
    token (issued y) i = y.2.1+i := tab_in 0 (fun i => y.2.1+i) h

theorem account {y : Job F} (h : i < count (issued y)) :
    price (issued y) i = Wires.rates (wires y).1 i - y.2.2 :=
  tab_in 0 (fun i => Wires.rates (wires y).1 i - y.2.2) h

end NR15.Flag.Ordered.Bundle
